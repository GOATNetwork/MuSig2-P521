use crate::errors::VerifyError;
use crate::{
    compute_challenge_hash_tweak, AdaptorSignature, CompactSignature, Keypair, LiftedSignature,
    NonceSeed,
};

use secp::vartime::PointTable;
use secp::{MaybePoint, MaybeScalar, Point, Scalar, G};

#[cfg(any(test, feature = "rand"))]
use rand::SeedableRng as _;

use subtle::ConstantTimeEq as _;

/// Create a libp521 Schnorr adaptor signature on the given message with a single private key.
///
/// The resulting signature is verifiably encrypted under the given `adaptor_point`,
/// such that it can only be considered valid under libp521 if it is then
/// _adapted_ using the discrete log of `adaptor_point`. See
/// [`AdaptorSignature::adapt`] to decrypt it once you know the adaptor secret.
///
/// You can also compute the adaptor secret from the final decrypted signature,
/// if you can find it.
///
/// This is provided in case MuSig implementations may wish to make use of
/// signatures to non-interactively prove the origin of a message. For example,
/// if all messages between co-signers are signed, then peers can assign blame
/// to any dishonest signers by sharing a copy of their dishonest message, which
/// will bear their signature.
pub fn sign_solo_adaptor(
    seckey: impl Into<Keypair>,
    message: impl AsRef<[u8]>,
    nonce_seed: impl Into<NonceSeed>,
    adaptor_point: impl Into<MaybePoint>,
) -> AdaptorSignature {
    let keypair: Keypair = seckey.into();
    let seckey: Scalar = keypair.seckey();
    let pubkey: Point = keypair.pubkey();
    let nonce_seed: NonceSeed = nonce_seed.into();
    let d = seckey;

    let h = crate::ciphersuite::TaggedHash::new(crate::hash::tags::BIP0340_AUX)
        .update(&nonce_seed.0)
        .to_bytes();

    let t = crate::nonces::xor_slices(&h, &d.serialize());

    let adaptor_point: MaybePoint = adaptor_point.into();

    // libp521 derives an adaptor pre-signature's nonce under its own tag and
    // binds the adaptor point: k = H("schnorr/adaptor/nonce", w, C(P), C(T), m).

    let rand = match adaptor_point {
        MaybePoint::Infinity => {
            crate::ciphersuite::TaggedHash::new(crate::hash::tags::BIP0340_NONCE)
                .update(&t)
                .update(&crate::curve::encode(pubkey))
                .update(message.as_ref())
                .to_scalar()
        }
        MaybePoint::Valid(_) => crate::ciphersuite::TaggedHash::new(b"schnorr/adaptor/nonce")
            .update(&t)
            .update(&crate::curve::encode(pubkey))
            .update(&adaptor_point.serialize())
            .update(message.as_ref())
            .to_scalar(),
    };

    // BIP340 says to fail if we get a nonce reducing to zero, but this is so
    // unlikely that the failure condition is not worth it. Default to 1 instead.
    let prenonce = match rand {
        MaybeScalar::Zero => Scalar::one(),
        MaybeScalar::Valid(k) => k,
    };

    let R = prenonce * G; // encrypted nonce

    // Infinity only if `T = -k*G`, and `k` is a hash of `T`. Verification
    // rejects that case.
    let adapted_nonce = R + adaptor_point;

    let k = prenonce;

    let nonce_x_bytes = crate::curve::encode(adapted_nonce);
    let e: MaybeScalar = compute_challenge_hash_tweak(&nonce_x_bytes, &pubkey, message);

    let s = k + e * d;

    AdaptorSignature::new(R, s)
}

/// Create a [BIP340-compatible](https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki)
/// Schnorr signature on the given message with a single private key.
///
/// This is provided in case MuSig implementations may wish to make use of
/// signatures to non-interactively prove the origin of a message. For example,
/// if all messages between co-signers are signed, then peers can assign blame
/// to any dishonest signers by sharing a copy of their dishonest message, which
/// will bear their signature.
///
/// This function is effectively the same as [`sign_solo_adaptor`] but passing
/// [`MaybePoint::Infinity`] as the adaptor point.
pub fn sign_solo<T>(
    seckey: impl Into<Keypair>,
    message: impl AsRef<[u8]>,
    nonce_seed: impl Into<NonceSeed>,
) -> T
where
    T: From<LiftedSignature>,
{
    sign_solo_adaptor(seckey, message, nonce_seed, MaybePoint::Infinity)
        .adapt(MaybeScalar::Zero)
        .map(T::from)
        .expect("signing with empty adaptor should never result in an adaptor failure")
}

/// Verifies a [BIP340-compatible](https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki)
/// Schnorr adaptor signature, which could be aggregated or from a single-signer.
///
/// The signature will verify only if it is encrypted under the given adaptor point.
///
/// The `signature` argument is parsed as a [`LiftedSignature`]. You may pass any
/// type which converts fallibly to a [`LiftedSignature`], including `&[u8]`, `[u8; 64]`,
/// [`CompactSignature`], and so on.
///
/// Returns an error if the adaptor signature is invalid, which includes
/// if the signature has been decrypted and is a fully valid signature.
pub fn verify_single_adaptor(
    pubkey: impl Into<Point>,
    adaptor_signature: &AdaptorSignature,
    message: impl AsRef<[u8]>,
    adaptor_point: impl Into<MaybePoint>,
) -> Result<(), VerifyError> {
    let pubkey: Point = pubkey.into();
    adaptor_check(
        &pubkey,
        adaptor_signature,
        message,
        adaptor_point,
        |s, e| MaybePoint::lincomb_with_generator_vartime(s, &[(-MaybePoint::from(pubkey), e)]),
    )
}

/// Verifies an adaptor signature as [`verify_single_adaptor`] does, under a key prepared for many verifications.
///
/// `adaptor::verify_single_prepared` gives the same results as `adaptor::verify_single`, faster when one key verifies
/// many adaptor signatures.
pub fn verify_single_adaptor_prepared(
    pubkey: &PreparedPubkey,
    adaptor_signature: &AdaptorSignature,
    message: impl AsRef<[u8]>,
    adaptor_point: impl Into<MaybePoint>,
) -> Result<(), VerifyError> {
    adaptor_check(
        &pubkey.pubkey,
        adaptor_signature,
        message,
        adaptor_point,
        |s, e| pubkey.combine(s, e),
    )
}

/// `combine(s, e)` must be `sG - eD` for the public key `D`.
fn adaptor_check(
    pubkey: &Point,
    adaptor_signature: &AdaptorSignature,
    message: impl AsRef<[u8]>,
    adaptor_point: impl Into<MaybePoint>,
    combine: impl FnOnce(MaybeScalar, MaybeScalar) -> MaybePoint,
) -> Result<(), VerifyError> {
    use VerifyError::BadSignature;

    let &AdaptorSignature { R, s } = adaptor_signature;

    // Infinity serializes as 66 zero bytes, which also encode the finite
    // point with `x = 0`. With `R = -T` the challenge would not depend on
    // `T`, and anyone could build an accepted pre-signature, which no secret
    // can complete, from `T = e*P - s*G`.
    let adapted_nonce = (R + adaptor_point.into())
        .into_option()
        .ok_or(BadSignature)?;
    let nonce_x_bytes = crate::curve::encode(adapted_nonce);
    let e: MaybeScalar = compute_challenge_hash_tweak(&nonce_x_bytes, pubkey, message);

    // sG = R + eD, with public inputs only, so in variable time, as
    // sG - eD = R on one chain of doublings.
    if combine(s, e) != R {
        return Err(BadSignature);
    }

    Ok(())
}

/// Verifies a [BIP340-compatible](https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki)
/// Schnorr signature, which could be aggregated or from a single-signer.
///
/// The `signature` argument is parsed as a [`CompactSignature`]. You may pass any
/// type which converts fallibly to a [`CompactSignature`], including `&[u8]`, `[u8; 64]`,
/// [`LiftedSignature`], and so on.
///
/// Returns an error if the signature is invalid.
pub fn verify_single(
    pubkey: impl Into<Point>,
    signature: impl TryInto<CompactSignature>,
    message: impl AsRef<[u8]>,
) -> Result<(), VerifyError> {
    let pubkey: Point = pubkey.into();
    single_check(&pubkey, signature, message, |s, e| {
        MaybePoint::lincomb_with_generator_vartime(s, &[(-MaybePoint::from(pubkey), e)])
    })
}

/// A public key with tables of its multiples, for verifying many signatures under it, such as the aggregated key of a
/// committee that signs many messages. It takes about as long to make as two verifications and holds about 74 KB.
/// [`verify_single_prepared`] and `adaptor::verify_single_prepared` then take less than half as long as
/// [`verify_single`] and `adaptor::verify_single` (Draft 4), with the same results.
#[derive(Clone, Debug)]
pub struct PreparedPubkey {
    pubkey: Point,
    negated: PointTable,
}

impl PreparedPubkey {
    /// Makes the tables of a public key.
    pub fn new(pubkey: impl Into<Point>) -> PreparedPubkey {
        let pubkey: Point = pubkey.into();
        PreparedPubkey {
            pubkey,
            negated: PointTable::new(-pubkey),
        }
    }

    /// The public key.
    pub fn pubkey<T: From<Point>>(&self) -> T {
        T::from(self.pubkey)
    }

    /// `sG - eD` for this key `D`.
    fn combine(&self, s: MaybeScalar, e: MaybeScalar) -> MaybePoint {
        MaybePoint::lincomb_with_tables_vartime(s, &[(&self.negated, e)], &[])
    }
}

impl From<Point> for PreparedPubkey {
    fn from(pubkey: Point) -> PreparedPubkey {
        PreparedPubkey::new(pubkey)
    }
}

/// Verifies a signature as [`verify_single`] does, under a key prepared for many verifications, with the same results,
/// faster when one key verifies many signatures.
pub fn verify_single_prepared(
    pubkey: &PreparedPubkey,
    signature: impl TryInto<CompactSignature>,
    message: impl AsRef<[u8]>,
) -> Result<(), VerifyError> {
    single_check(&pubkey.pubkey, signature, message, |s, e| {
        pubkey.combine(s, e)
    })
}

/// `combine(s, e)` must be `sG - eD` for the public key `D`.
fn single_check(
    pubkey: &Point,
    signature: impl TryInto<CompactSignature>,
    message: impl AsRef<[u8]>,
    combine: impl FnOnce(MaybeScalar, MaybeScalar) -> MaybePoint,
) -> Result<(), VerifyError> {
    use VerifyError::BadSignature;

    let CompactSignature { rx, s } = signature.try_into().map_err(|_| BadSignature)?;
    let e: MaybeScalar = compute_challenge_hash_tweak(&rx, pubkey, message);

    // Instead of the usual sG = R + eD schnorr equation, we swap things around
    // slightly, thus avoiding the need to decode the packed nonce.
    //
    // sG = R + eD
    // R = sG - eD
    //
    // Every input is public, so this uses variable-time arithmetic, negating
    // the point rather than the challenge so that a short challenge stays short.
    let verification_point = combine(s, e).not_inf().map_err(|_| BadSignature)?;

    let valid = crate::curve::encode(verification_point).ct_eq(&rx);
    if bool::from(valid) {
        Ok(())
    } else {
        Err(BadSignature)
    }
}

/// Represents a pre-processed entry in a batch of signatures to be verified.
/// This can encapsulate either a normal BIP340 signature, or an adaptor signature.
///
/// To verify a large number of signatures efficiently, pass a slice of
/// [`BatchVerificationRow`] to [`verify_batch`].
#[cfg(any(test, feature = "rand"))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchVerificationRow {
    pubkey: Point,
    challenge: MaybeScalar,
    R: MaybePoint,
    s: MaybeScalar,
    /// An adaptor row whose adapted nonce is infinity, which
    /// [`verify_single_adaptor`] rejects; it fails the batch.
    infinite_nonce: bool,
}

#[cfg(any(test, feature = "rand"))]
impl BatchVerificationRow {
    /// Construct a row in a batch verification table from a given BIP340 signature.
    pub fn from_signature<M: AsRef<[u8]>>(
        pubkey: impl Into<Point>,
        message: M,
        signature: LiftedSignature,
    ) -> Self {
        let pubkey = pubkey.into();
        let challenge = compute_challenge_hash_tweak(
            &crate::curve::encode(signature.R),
            &pubkey,
            message.as_ref(),
        );

        BatchVerificationRow {
            pubkey,
            challenge,
            R: MaybePoint::Valid(signature.R),
            s: signature.s,
            infinite_nonce: false,
        }
    }

    /// Construct a row in a batch verification table from a given BIP340 adaptor signature.
    pub fn from_adaptor_signature<M: AsRef<[u8]>>(
        pubkey: impl Into<Point>,
        message: M,
        adaptor_signature: AdaptorSignature,
        adaptor_point: MaybePoint,
    ) -> Self {
        let pubkey = pubkey.into();
        let adapted_nonce = adaptor_signature.R + adaptor_point;

        let challenge = compute_challenge_hash_tweak(
            &crate::curve::encode(adapted_nonce),
            &pubkey,
            message.as_ref(),
        );

        BatchVerificationRow {
            pubkey,
            challenge,
            R: adaptor_signature.R,
            s: adaptor_signature.s,
            infinite_nonce: adapted_nonce.is_infinity(),
        }
    }
}

/// Runs [BIP340](https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki)
/// batch verification on a collection of schnorr signatures.
///
/// Batch verification checks a table of pubkeys, messages, and
/// signatures and returns an error if any signatures in the
/// collection are not valid for the corresponding `(pubkey, message)`
/// pair.
///
/// Batch verification enables noteworthy speedups when verifying
/// large numbers of signatures, but does not give any indication
/// of _which_ signature(s) were invalid upon failure. Manual
/// investigation would be needed to narrow down which signature(s)
/// caused the verification to fail.
///
/// This requires the `rand` library for access to a seedable CSPRNG.
/// The RNG is seeded with all the pubkeys, messages, and signatures
/// rather than being truly random.
#[cfg(any(test, feature = "rand"))]
pub fn verify_batch(rows: &[BatchVerificationRow]) -> Result<(), VerifyError> {
    if rows.iter().any(|row| row.infinite_nonce) {
        return Err(VerifyError::BadSignature);
    }

    // Seed the CSPRNG
    let mut rng = {
        let mut seed_state = crate::ciphersuite::TaggedHash::new(b"pqmusig2/batch/seed");

        // Challenges commit to the pubkey, nonce, and message. That's why
        // we're not explicitly seeding the RNG with the pubkey, nonce, and message
        // as suggested by BIP340.
        for row in rows {
            seed_state.update(&row.challenge.serialize());
        }

        for row in rows {
            seed_state.update(&row.s.serialize());
        }
        let mut seed = [0u8; 32];
        seed.copy_from_slice(&seed_state.to_vec(32));
        rand::rngs::StdRng::from_seed(seed)
    };

    let mut lhs = MaybeScalar::Zero;
    let mut rhs_terms = Vec::<MaybePoint>::with_capacity(rows.len() * 2);

    for (i, row) in rows.iter().enumerate() {
        let random = if i == 0 {
            Scalar::one()
        } else {
            Scalar::random(&mut rng)
        };

        let pubkey = row.pubkey;

        lhs += row.s * random;
        rhs_terms.push(row.R * random);
        rhs_terms.push((random * row.challenge) * pubkey);
    }

    // (s1*a1 + s2*a2 + ... + sn*an)G ?= (a1*R1) + (a2*R2) + ... + (an*Rn) +
    //                                   (a1*e1*P1) + (a2*e2*P2) + ... + (an*en*Pn)
    let rhs = MaybePoint::sum(rhs_terms);
    if lhs * G == rhs {
        Ok(())
    } else {
        Err(VerifyError::BadSignature)
    }
}
