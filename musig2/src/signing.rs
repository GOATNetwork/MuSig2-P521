use crate::errors::{SigningError, VerifyError};
#[cfg(feature = "rand")]
use crate::errors::BatchVerifyError;
use crate::{AggNonce, KeyAggContext, Keypair, PubNonce, SecNonce};

use secp::{MaybePoint, MaybeScalar, Point, Scalar, G};


/// The size of a serialized partial signature in bytes.
/// Fork addition: derived from the active backend. secp256k1 gives 32,
/// unchanged; P-384 gives 48.
pub const PARTIAL_SIGNATURE_SIZE: usize = crate::widths::PARTIAL_SIG;

/// Partial signatures are just scalars in the range `[0, n)`.
///
/// See the documentation of [`secp::MaybeScalar`] for the
/// parsing, serializing, and conversion traits available
/// on this type.
pub type PartialSignature = MaybeScalar;

/// Computes the challenge hash `e` for for a signature. You probably don't need
/// to call this directly. Instead use [`sign_solo`][crate::sign_solo] or
/// [`sign_partial`][crate::sign_partial].
pub fn compute_challenge_hash_tweak<S: From<MaybeScalar>>(
    final_nonce_xonly: &[u8; crate::widths::XONLY_PUBKEY],
    aggregated_pubkey: &Point,
    message: impl AsRef<[u8]>,
) -> S {
    let e = crate::ciphersuite::TaggedHash::new(crate::hash::tags::BIP0340_CHALLENGE)
        .update(final_nonce_xonly)
        .update(&crate::curve::encode(*aggregated_pubkey))
        .update(message.as_ref())
        .to_scalar();

    S::from(e)
}

/// Compute a partial signature on a message encrypted under an adaptor point.
///
/// The partial signature returned from this function is a potentially-zero
/// scalar value which can then be passed to other signers for verification
/// and aggregation.
///
/// Once aggregated, the signature must be adapted with the discrete log
/// (secret key) of `adaptor_point` for the signature to be considered valid.
///
/// Returns [`SigningError::UnknownKey`] if the given secret key does not belong to this
/// `key_agg_ctx`.
///
/// Returns [`SigningError::SecNoncePubkeyMismatch`] if the provided [`SecNonce`] was
/// generated for a different participant's pubkey.
///
/// As an added safety, we also verify the partial signature before returning it.
/// If this check fails, this function returns [`SigningError::SelfVerifyFail`].
pub fn sign_partial_adaptor<T: From<PartialSignature>>(
    key_agg_ctx: &KeyAggContext,
    seckey: impl Into<Keypair>,
    secnonce: SecNonce,
    aggregated_nonce: &AggNonce,
    adaptor_point: impl Into<MaybePoint>,
    message: impl AsRef<[u8]>,
) -> Result<T, SigningError> {
    let adaptor_point: MaybePoint = adaptor_point.into();
    let keypair: Keypair = seckey.into();
    let seckey: Scalar = keypair.seckey();
    let pubkey: Point = keypair.pubkey();

    // As a side-effect, looking up the cached key coefficient also confirms
    // the individual key is indeed part of the aggregated key.
    let key_coeff = key_agg_ctx
        .key_coefficient(pubkey)
        .ok_or(SigningError::UnknownKey)?;

    if secnonce.pubkey != pubkey {
        return Err(SigningError::SecNoncePubkeyMismatch);
    }

    let aggregated_pubkey = key_agg_ctx.pubkey;
    let pubnonce = secnonce.public_nonce();

    let b: MaybeScalar = aggregated_nonce.nonce_coefficient(aggregated_pubkey, &message);
    let final_nonce: Point = aggregated_nonce
        .checked_final_nonce(b)
        .ok_or(SigningError::InvalidAggregatedNonce)?;
    let adapted_nonce = final_nonce + adaptor_point;

    // `d` is negated if only one of the parity accumulator OR the aggregated pubkey
    // has odd parity.
    let d = seckey.negate_if(crate::curve::parity(&aggregated_pubkey) ^ key_agg_ctx.parity_acc);

    let nonce_x_bytes = crate::curve::encode(adapted_nonce);
    let e: MaybeScalar = compute_challenge_hash_tweak(&nonce_x_bytes, &aggregated_pubkey, &message);

    // if has_even_Y(R):
    //   k = k1 + b*k2
    // else:
    //   k = (n-k1) + b(n-k2)
    //     = n - (k1 + b*k2)
    let secnonce_sum = (secnonce.k1 + b * secnonce.k2).negate_if(crate::curve::parity_maybe(adapted_nonce));

    // s = k + e*a*d
    let partial_signature = secnonce_sum + (e * key_coeff * d);

    // Self-verify with constant-time arithmetic. `s` stays secret until it
    // is returned: if this check fails, for example after a fault, the faulty
    // `s` is discarded, and the variable-time verifier would already have
    // leaked its timing.
    //
    // s * G == ±(R1 + b * R2) + ±(e * a * P)
    if !self_check_ct(key_agg_ctx, partial_signature, pubkey, &pubnonce, b, e, adapted_nonce) {
        return Err(SigningError::SelfVerifyFail);
    }

    Ok(T::from(partial_signature))
}

/// Compute a partial signature on a message.
///
/// The partial signature returned from this function is a potentially-zero
/// scalar value which can then be passed to other signers for verification
/// and aggregation.
///
/// This is equivalent to invoking [`sign_partial_adaptor`], but passing
/// [`MaybePoint::Infinity`] as the adaptor point.
///
/// Returns [`SigningError::UnknownKey`] if the given secret key does not belong to this
/// `key_agg_ctx`.
///
/// Returns [`SigningError::SecNoncePubkeyMismatch`] if the provided [`SecNonce`] was
/// generated for a different participant's pubkey.
///
/// As an added safety, we also verify the partial signature before returning it.
/// If this check fails, this function returns [`SigningError::SelfVerifyFail`].
pub fn sign_partial<T: From<PartialSignature>>(
    key_agg_ctx: &KeyAggContext,
    seckey: impl Into<Keypair>,
    secnonce: SecNonce,
    aggregated_nonce: &AggNonce,
    message: impl AsRef<[u8]>,
) -> Result<T, SigningError> {
    sign_partial_adaptor(
        key_agg_ctx,
        seckey,
        secnonce,
        aggregated_nonce,
        MaybePoint::Infinity,
        message,
    )
}

/// Verify a partial signature, usually from an untrusted co-signer,
/// which has been encrypted under an adaptor point.
///
/// If `verify_partial_adaptor` succeeds for every signature in
/// a signing session, the resulting aggregated signature is guaranteed
/// to be valid once it is adapted with the discrete log (secret key)
/// of `adaptor_point`.
///
/// Returns an error if the given public key doesn't belong to the
/// `key_agg_ctx`, or if the signature is invalid.
pub fn verify_partial_adaptor(
    key_agg_ctx: &KeyAggContext,
    partial_signature: impl Into<PartialSignature>,
    aggregated_nonce: &AggNonce,
    adaptor_point: impl Into<MaybePoint>,
    individual_pubkey: impl Into<Point>,
    individual_pubnonce: &PubNonce,
    message: impl AsRef<[u8]>,
) -> Result<(), VerifyError> {
    SessionVerificationContext::new(key_agg_ctx, aggregated_nonce, adaptor_point, message)?
        .verify(partial_signature, individual_pubkey, individual_pubnonce)
}

/// The public values that every partial signature in one signing session
/// shares: the nonce coefficient `b`, the final nonce, the challenge `e` and
/// both parities.
///
/// [`verify_partial`] and [`verify_partial_adaptor`] recompute these for
/// every call, which costs a hash, a scalar multiplication and a second hash
/// per signer. A coordinator checking all signers' partial signatures can
/// compute them once with [`SessionVerificationContext::new`] and then call
/// [`SessionVerificationContext::verify`] for each signer. Both paths give the
/// same result.
#[derive(Clone)]
pub struct SessionVerificationContext<'a> {
    key_agg_ctx: &'a KeyAggContext,
    b: MaybeScalar,
    e: MaybeScalar,
    nonce_parity: subtle::Choice,
    challenge_parity: subtle::Choice,
}

impl<'a> SessionVerificationContext<'a> {
    /// Computes the shared values of a signing session. Pass
    /// [`MaybePoint::Infinity`] as `adaptor_point` for a session without an
    /// adaptor.
    ///
    /// Returns an error if the aggregated nonce is invalid, which on P-521
    /// includes any of `R1`, `R2` or the final nonce at infinity.
    pub fn new(
        key_agg_ctx: &'a KeyAggContext,
        aggregated_nonce: &AggNonce,
        adaptor_point: impl Into<MaybePoint>,
        message: impl AsRef<[u8]>,
    ) -> Result<Self, VerifyError> {
        let aggregated_pubkey = key_agg_ctx.pubkey;
        let message = message.as_ref();

        let b: MaybeScalar = aggregated_nonce.nonce_coefficient(aggregated_pubkey, message);
        let final_nonce: Point = aggregated_nonce
            .checked_final_nonce(b)
            .ok_or(VerifyError::BadSignature)?;
        let adapted_nonce = final_nonce + adaptor_point.into();

        let nonce_x_bytes = crate::curve::encode(adapted_nonce);
        let e: MaybeScalar = compute_challenge_hash_tweak(&nonce_x_bytes, &aggregated_pubkey, message);

        Ok(SessionVerificationContext {
            key_agg_ctx,
            b,
            e,
            nonce_parity: crate::curve::parity_maybe(adapted_nonce),
            challenge_parity: crate::curve::parity(&aggregated_pubkey) ^ key_agg_ctx.parity_acc,
        })
    }

    /// Verifies one signer's partial signature against this session.
    ///
    /// Returns an error if the public key doesn't belong to the session's
    /// [`KeyAggContext`], or if the signature is invalid.
    pub fn verify(
        &self,
        partial_signature: impl Into<PartialSignature>,
        individual_pubkey: impl Into<Point>,
        individual_pubnonce: &PubNonce,
    ) -> Result<(), VerifyError> {
        let partial_signature: MaybeScalar = partial_signature.into();

        // As a side-effect, looking up the cached effective key also confirms
        // the individual key is indeed part of the aggregated key.
        let effective_pubkey: MaybePoint = self
            .key_agg_ctx
            .effective_pubkey(individual_pubkey)
            .ok_or(VerifyError::UnknownKey)?;

        // s * G == ±(R1 + b * R2) + ±(g * gacc * e * a * P)
        //
        // Every input is public, so this uses variable-time arithmetic: s * G
        // from the generator table, and the right side as one linear
        // combination. Negate the points rather than the scalars, so that a
        // short challenge stays short.
        let rhs = MaybePoint::lincomb_vartime([
            (MaybePoint::from(individual_pubnonce.R1).negate_if(self.nonce_parity), MaybeScalar::one()),
            (MaybePoint::from(individual_pubnonce.R2).negate_if(self.nonce_parity), self.b),
            (effective_pubkey.negate_if(self.challenge_parity), self.e),
        ]);

        if partial_signature.base_point_mul_vartime() != rhs {
            return Err(VerifyError::BadSignature);
        }

        Ok(())
    }

    /// Verifies every signer's partial signature in this session at once,
    /// with one random linear combination of their verification equations:
    ///
    /// ```text
    /// (Σ ρ_i s_i) G == Σ ρ_i R1_i + Σ (ρ_i b) R2_i + Σ (ρ_i e) A_i
    /// ```
    ///
    /// (signs as in [`SessionVerificationContext::verify`]). `ρ_1 = 1`; every
    /// other weight is a fresh nonzero 256-bit integer from `rng`, drawn
    /// after all inputs are fixed. If any partial signature is invalid, the
    /// batch passes with probability at most about `2^-256`, the security
    /// level of P-521.
    ///
    /// When the batch fails, the failing partial signatures are found by
    /// bisection (see [`verify_batch_across_sessions`]), and
    /// [`BatchVerifyError::Invalid`] lists their positions, so a faulty signer
    /// can be identified. A single partial signature is verified directly.
    #[cfg(feature = "rand")]
    pub fn verify_batch<R: rand::RngCore + rand::CryptoRng>(
        &self,
        rng: &mut R,
        partial_signatures: &[PartialSignature],
        pubkeys: &[Point],
        pubnonces: &[PubNonce],
    ) -> Result<(), BatchVerifyError> {
        let n = partial_signatures.len();
        if pubkeys.len() != n || pubnonces.len() != n {
            return Err(BatchVerifyError::LengthMismatch);
        }
        if n == 0 {
            return Err(BatchVerifyError::Empty);
        }
        let session = [SessionBatch { context: self, partial_signatures, pubkeys, pubnonces }];
        let items: Vec<(usize, usize)> = (0..n).map(|i| (0, i)).collect();
        let invalid = find_invalid(rng, &session, self.key_agg_ctx, &items);
        if invalid.is_empty() {
            Ok(())
        } else {
            Err(BatchVerifyError::Invalid(invalid.into_iter().map(|(_, i)| i).collect()))
        }
    }
}

/// One session's partial signatures, for [`verify_batch_across_sessions`].
#[cfg(feature = "rand")]
#[derive(Clone)]
pub struct SessionBatch<'a> {
    /// The session's shared values.
    pub context: &'a SessionVerificationContext<'a>,
    /// The partial signatures to verify.
    pub partial_signatures: &'a [PartialSignature],
    /// Each partial signature's signer.
    pub pubkeys: &'a [Point],
    /// Each signer's public nonce in this session.
    pub pubnonces: &'a [PubNonce],
}

/// Verifies the partial signatures of many signing sessions by the same group
/// of signers at once, as one random linear combination.
///
/// Every session's verification equations are weighted and summed as in
/// [`SessionVerificationContext::verify_batch`], with a fresh nonzero
/// 256-bit weight `ρ_ij` for every partial signature but the first. Because
/// the sessions share the group's effective keys `A_i`, the key terms merge:
/// signer `i` contributes one term `c_i·A_i` with `c_i = Σ_j ρ_ij·(±e_j)`,
/// not one per session. A batch of `M` sessions of `N` signers therefore
/// combines about `2NM + N` points instead of `3NM`.
///
/// Sessions may use different messages, nonces and tweaks: tweaks change the
/// aggregated key but not the effective keys. Every session's context must
/// come from a [`KeyAggContext`] with the same ordered keys.
///
/// When the batch fails, the failing partial signatures are found by
/// bisection, each check with fresh weights. A failing batch proves that it
/// holds at least one invalid partial signature, so when the left half of a
/// failing set passes, the right half is known to fail without a check of its
/// own, and a failing set of one is invalid. `k` invalid partial signatures
/// among `n` cost about `k·log2(n)` batch checks of shrinking size.
/// [`CrossSessionVerifyError::Invalid`] lists the failing `(session,
/// position)` pairs in order.
#[cfg(feature = "rand")]
pub fn verify_batch_across_sessions<R: rand::RngCore + rand::CryptoRng>(
    rng: &mut R,
    sessions: &[SessionBatch<'_>],
) -> Result<(), crate::errors::CrossSessionVerifyError> {
    use crate::errors::CrossSessionVerifyError as E;

    let first = sessions.first().ok_or(E::Empty)?;
    let group = first.context.key_agg_ctx;
    for (j, session) in sessions.iter().enumerate() {
        let n = session.partial_signatures.len();
        if session.pubkeys.len() != n || session.pubnonces.len() != n {
            return Err(E::LengthMismatch(j));
        }
        if n == 0 {
            return Err(E::Empty);
        }
        let ctx = session.context.key_agg_ctx;
        if !std::ptr::eq(ctx, group)
            && (ctx.ordered_pubkeys != group.ordered_pubkeys
                || ctx.effective_pubkeys != group.effective_pubkeys)
        {
            return Err(E::DifferentGroup(j));
        }
    }

    let items: Vec<(usize, usize)> = sessions
        .iter()
        .enumerate()
        .flat_map(|(j, s)| (0..s.partial_signatures.len()).map(move |i| (j, i)))
        .collect();
    let invalid = find_invalid(rng, sessions, group, &items);
    if invalid.is_empty() {
        Ok(())
    } else {
        Err(E::Invalid(invalid))
    }
}

/// Returns the invalid `(session, position)` items, in order, checking the
/// whole set first and bisecting only if it fails.
#[cfg(feature = "rand")]
fn find_invalid<R: rand::RngCore + rand::CryptoRng>(
    rng: &mut R,
    sessions: &[SessionBatch<'_>],
    group: &KeyAggContext,
    items: &[(usize, usize)],
) -> Vec<(usize, usize)> {
    let mut invalid = Vec::new();
    bisect(rng, sessions, group, items, false, &mut invalid);
    invalid
}

#[cfg(feature = "rand")]
fn bisect<R: rand::RngCore + rand::CryptoRng>(
    rng: &mut R,
    sessions: &[SessionBatch<'_>],
    group: &KeyAggContext,
    items: &[(usize, usize)],
    known_to_fail: bool,
    invalid: &mut Vec<(usize, usize)>,
) {
    if !known_to_fail && combination_holds(rng, sessions, group, items) {
        return;
    }
    if items.len() == 1 {
        invalid.push(items[0]);
        return;
    }
    let (left, right) = items.split_at(items.len() / 2);
    if combination_holds(rng, sessions, group, left) {
        bisect(rng, sessions, group, right, true, invalid);
    } else {
        bisect(rng, sessions, group, left, true, invalid);
        bisect(rng, sessions, group, right, false, invalid);
    }
}

/// Checks one random linear combination of the given items' verification
/// equations, merging each signer's effective-key terms. A single item is
/// verified directly. An item whose key is outside `group` fails.
#[cfg(feature = "rand")]
fn combination_holds<R: rand::RngCore + rand::CryptoRng>(
    rng: &mut R,
    sessions: &[SessionBatch<'_>],
    group: &KeyAggContext,
    items: &[(usize, usize)],
) -> bool {
    if let [(j, i)] = *items {
        let s = &sessions[j];
        return s.context.verify(s.partial_signatures[i], s.pubkeys[i], &s.pubnonces[i]).is_ok();
    }

    let mut lhs = MaybeScalar::Zero;
    let mut key_coefficients = vec![MaybeScalar::Zero; group.effective_pubkeys.len()];
    let mut terms: Vec<(MaybePoint, MaybeScalar)> = Vec::with_capacity(2 * items.len() + key_coefficients.len());
    for (k, &(j, i)) in items.iter().enumerate() {
        let session = &sessions[j];
        let ctx = session.context;
        let Some(index) = group.pubkey_index(session.pubkeys[i]) else {
            return false;
        };
        let weight = if k == 0 { MaybeScalar::one() } else { batch_weight(rng) };
        lhs += weight * MaybeScalar::from(session.partial_signatures[i]);
        let nonce = &session.pubnonces[i];
        terms.push((MaybePoint::from(nonce.R1).negate_if(ctx.nonce_parity), weight));
        terms.push((MaybePoint::from(nonce.R2).negate_if(ctx.nonce_parity), weight * ctx.b));
        key_coefficients[index] += weight * ctx.e.negate_if(ctx.challenge_parity);
    }
    terms.extend(
        group
            .effective_pubkeys
            .iter()
            .copied()
            .zip(key_coefficients)
            .filter(|(_, c)| *c != MaybeScalar::Zero),
    );

    lhs.base_point_mul_vartime() == MaybePoint::lincomb_vartime_slice(&terms)
}

/// A uniform nonzero 256-bit batch weight. On 256-bit curves the draw is
/// reduced modulo the order, which changes it only with probability below
/// `2^-127`.
#[cfg(feature = "rand")]
fn batch_weight<R: rand::RngCore + rand::CryptoRng>(rng: &mut R) -> MaybeScalar {
    loop {
        let mut bytes = [0u8; crate::widths::SCALAR];
        rng.fill_bytes(&mut bytes[crate::widths::SCALAR - 32..]);
        let weight = MaybeScalar::reduce_from(&bytes);
        if weight != MaybeScalar::Zero {
            return weight;
        }
    }
}

/// The partial signature check with constant-time arithmetic only, for a
/// signer checking its own share before releasing it:
///
/// `s * G == ±(R1 + b * R2) + ±(e * a * P)`
fn self_check_ct(
    key_agg_ctx: &KeyAggContext,
    partial_signature: MaybeScalar,
    pubkey: Point,
    pubnonce: &PubNonce,
    b: MaybeScalar,
    e: MaybeScalar,
    adapted_nonce: MaybePoint,
) -> bool {
    let Some(effective_pubkey) = key_agg_ctx.effective_pubkey::<MaybePoint>(pubkey) else {
        return false;
    };
    let challenge_parity = crate::curve::parity(&key_agg_ctx.pubkey) ^ key_agg_ctx.parity_acc;
    let expected = (pubnonce.R1 + b * pubnonce.R2).negate_if(crate::curve::parity_maybe(adapted_nonce))
        + (e * effective_pubkey).negate_if(challenge_parity);
    partial_signature * G == expected
}

/// Verify a partial signature, usually from an untrusted co-signer.
///
/// If `verify_partial` succeeds for every signature in
/// a signing session, the resulting aggregated signature is guaranteed
/// to be valid.
///
/// This function is effectively the same as invoking [`verify_partial_adaptor`]
/// but passing [`MaybePoint::Infinity`] as the adaptor point.
///
/// Returns an error if the given public key doesn't belong to the
/// `key_agg_ctx`, or if the signature is invalid.
pub fn verify_partial(
    key_agg_ctx: &KeyAggContext,
    partial_signature: impl Into<PartialSignature>,
    aggregated_nonce: &AggNonce,
    individual_pubkey: impl Into<Point>,
    individual_pubnonce: &PubNonce,
    message: impl AsRef<[u8]>,
) -> Result<(), VerifyError> {
    verify_partial_adaptor(
        key_agg_ctx,
        partial_signature,
        aggregated_nonce,
        MaybePoint::Infinity,
        individual_pubkey,
        individual_pubnonce,
        message,
    )
}

// Fork note: gated out under p384. These tests embed secp256k1 test
// vectors -- BIP-340 CSV rows, fixed 32- and 64-byte arrays -- and are
// not meaningful for a wider curve. P-384 coverage lives in
// tests/p384_e2e.rs and tests/p384_musig2.rs.
#[cfg(test)]
mod self_check_tests {
    use super::*;

    #[cfg(feature = "rand")]
    #[test]
    fn self_check_rejects_a_faulty_share() {
        let mut rng = rand::thread_rng();
        let keypairs: Vec<Keypair> = (0..3).map(|_| Keypair::new(Scalar::random(&mut rng))).collect();
        let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
        let ctx = KeyAggContext::new(pubkeys.clone()).unwrap();
        let message = b"self check";
        let secnonces: Vec<SecNonce> =
            keypairs.iter().map(|kp| SecNonce::build_with_seckey(&mut rng, *kp).build()).collect();
        let pubnonces: Vec<PubNonce> = secnonces.iter().map(|n| n.public_nonce()).collect();
        let aggnonce = AggNonce::sum(pubnonces.iter());

        let b: MaybeScalar = aggnonce.nonce_coefficient(ctx.pubkey, message);
        let adapted_nonce = MaybePoint::from(aggnonce.checked_final_nonce(b).unwrap());
        let e: MaybeScalar = compute_challenge_hash_tweak(&crate::curve::encode(adapted_nonce), &ctx.pubkey, message);

        let s: PartialSignature =
            sign_partial(&ctx, keypairs[0], secnonces.into_iter().next().unwrap(), &aggnonce, message).unwrap();
        assert!(self_check_ct(&ctx, s, pubkeys[0], &pubnonces[0], b, e, adapted_nonce));
        assert!(!self_check_ct(&ctx, s + MaybeScalar::one(), pubkeys[0], &pubnonces[0], b, e, adapted_nonce));
        assert!(!self_check_ct(&ctx, s, pubkeys[1], &pubnonces[0], b, e, adapted_nonce));
        assert!(!self_check_ct(&ctx, s, pubkeys[0], &pubnonces[1], b, e, adapted_nonce));
        let stranger = Scalar::random(&mut rng) * G;
        assert!(!self_check_ct(&ctx, s, stranger, &pubnonces[0], b, e, adapted_nonce));
    }
}

#[cfg(all(test, not(feature = "p384"), not(feature = "p521")))]
mod tests {
    use super::*;
    use crate::errors::DecodeError;
    use crate::testhex;

    #[test]
    fn sign_partial_rejects_secnonce_bound_to_different_pubkey() {
        let seckey = Scalar::try_from([0x11; 32]).unwrap();
        let other_seckey = Scalar::try_from([0x22; 32]).unwrap();

        let pubkey = seckey.base_point_mul();
        let other_pubkey = other_seckey.base_point_mul();
        let key_agg_ctx = KeyAggContext::new([pubkey]).unwrap();
        let aggregated_pubkey: Point = key_agg_ctx.aggregated_pubkey();
        let message = b"key-bound nonce regression";

        let secnonce = SecNonce::generate([0xAA; 32], seckey, aggregated_pubkey, message, b"");
        let mut secnonce_bytes: Vec<u8> = secnonce.into();
        secnonce_bytes.truncate(64);
        secnonce_bytes.extend_from_slice(&other_pubkey.serialize());

        let mismatched_secnonce = SecNonce::from_bytes(&secnonce_bytes).unwrap();
        let aggregated_nonce = AggNonce::sum([mismatched_secnonce.public_nonce()]);

        let err = sign_partial::<PartialSignature>(
            &key_agg_ctx,
            seckey,
            mismatched_secnonce,
            &aggregated_nonce,
            message,
        )
        .expect_err("sign_partial accepted a secnonce bound to another public key");

        assert_eq!(err, SigningError::SecNoncePubkeyMismatch);
    }

    #[test]
    fn sign_partial_reports_unknown_key_before_secnonce_mismatch() {
        fn scalar(value: u128) -> Scalar {
            Scalar::try_from(value).unwrap()
        }

        let member_seckey = scalar(1);
        let signing_seckey = scalar(2);
        let nonce_pubkey = scalar(3).base_point_mul();

        let key_agg_ctx = KeyAggContext::new([member_seckey.base_point_mul()]).unwrap();
        let secnonce = SecNonce::new(scalar(4), scalar(5), nonce_pubkey);
        let aggregated_nonce = AggNonce::sum([secnonce.public_nonce()]);

        let err = sign_partial::<PartialSignature>(
            &key_agg_ctx,
            signing_seckey,
            secnonce,
            &aggregated_nonce,
            b"unknown key takes precedence",
        )
        .expect_err("sign_partial accepted a signer outside the key aggregation context");

        assert_eq!(err, SigningError::UnknownKey);
    }

    #[test]
    fn test_partial_sign_and_verify() {
        const SIGN_VERIFY_VECTORS: &[u8] = include_bytes!("test_vectors/sign_verify_vectors.json");

        #[derive(serde::Deserialize)]
        struct ValidSignVerifyTestCase {
            key_indices: Vec<usize>,
            nonce_indices: Vec<usize>,
            aggnonce_index: usize,
            msg_index: usize,
            signer_index: usize,
            expected: MaybeScalar,
        }

        #[derive(serde::Deserialize, Clone)]
        struct SignError {
            signer: Option<usize>,
            contrib: Option<String>,
        }

        #[derive(serde::Deserialize, Clone)]
        struct SignErrorTestCase {
            key_indices: Vec<usize>,
            aggnonce_index: usize,
            msg_index: usize,
            secnonce_index: usize,
            error: SignError,
            comment: String,
        }

        #[derive(serde::Deserialize)]
        struct VerifyFailTestCase {
            #[serde(rename = "sig", deserialize_with = "testhex::deserialize")]
            partial_signature: Vec<u8>,
            key_indices: Vec<usize>,
            nonce_indices: Vec<usize>,
            msg_index: usize,
            signer_index: usize,
            comment: String,
        }

        #[derive(serde::Deserialize)]
        struct VerifyErrorTestCase {
            #[serde(rename = "sig", deserialize_with = "testhex::deserialize")]
            partial_signature: Vec<u8>,
            key_indices: Vec<usize>,
            nonce_indices: Vec<usize>,
            error: SignError,
            comment: String,
        }

        #[derive(serde::Deserialize)]
        struct SignVerifyVectors {
            #[serde(rename = "sk")]
            seckey: Scalar,

            #[serde(deserialize_with = "testhex::deserialize_vec")]
            pubkeys: Vec<[u8; 33]>,

            #[serde(rename = "secnonces", deserialize_with = "testhex::deserialize_vec")]
            secret_nonces: Vec<[u8; 97]>,

            #[serde(rename = "pnonces", deserialize_with = "testhex::deserialize_vec")]
            public_nonces: Vec<[u8; 66]>,

            #[serde(rename = "aggnonces", deserialize_with = "testhex::deserialize_vec")]
            aggregated_nonces: Vec<[u8; 66]>,

            #[serde(rename = "msgs", deserialize_with = "testhex::deserialize_vec")]
            messages: Vec<Vec<u8>>,

            valid_test_cases: Vec<ValidSignVerifyTestCase>,
            sign_error_test_cases: Vec<SignErrorTestCase>,
            verify_fail_test_cases: Vec<VerifyFailTestCase>,
            verify_error_test_cases: Vec<VerifyErrorTestCase>,
        }

        let vectors: SignVerifyVectors = serde_json::from_slice(SIGN_VERIFY_VECTORS)
            .expect("error parsing test vectors from sign_verify.json");

        let secnonce = SecNonce::try_from(vectors.secret_nonces[0].as_ref())
            .expect("error parsing secret nonce");

        for (test_index, test_case) in vectors.valid_test_cases.into_iter().enumerate() {
            let pubkeys: Vec<Point> = test_case
                .key_indices
                .into_iter()
                .map(|i| {
                    Point::try_from(&vectors.pubkeys[i]).unwrap_or_else(|_| {
                        panic!(
                            "invalid pubkey used in valid test: {}",
                            base16ct::lower::encode_string(&vectors.pubkeys[i])
                        )
                    })
                })
                .collect();

            let signer_pubkey = pubkeys[test_case.signer_index];
            assert_eq!(signer_pubkey, vectors.seckey.base_point_mul());

            let aggnonce_bytes = &vectors.aggregated_nonces[test_case.aggnonce_index];
            let aggregated_nonce = AggNonce::from_bytes(aggnonce_bytes).unwrap_or_else(|_| {
                panic!(
                    "invalid aggregated nonce used in valid test case: {}",
                    base16ct::lower::encode_string(aggnonce_bytes)
                )
            });

            let key_agg_ctx =
                KeyAggContext::new(pubkeys).expect("error constructing key aggregation context");

            let message = &vectors.messages[test_case.msg_index];

            let partial_signature: PartialSignature = sign_partial(
                &key_agg_ctx,
                vectors.seckey,
                secnonce.duplicate(),
                &aggregated_nonce,
                message,
            )
            .expect("error during partial signing");

            assert_eq!(
                partial_signature, test_case.expected,
                "partial signature does not match expected for test case {}",
                test_index,
            );

            let adaptor_secret = MaybeScalar::Valid(vectors.seckey);
            let adaptor_point = adaptor_secret * G;
            let partial_adaptor_signature: PartialSignature = sign_partial_adaptor(
                &key_agg_ctx,
                vectors.seckey,
                secnonce.duplicate(),
                &aggregated_nonce,
                adaptor_point,
                message,
            )
            .expect("error during partial adaptor signing");

            let public_nonces: Vec<PubNonce> = test_case
                .nonce_indices
                .into_iter()
                .map(|i| {
                    PubNonce::from_bytes(&vectors.public_nonces[i]).unwrap_or_else(|_| {
                        panic!(
                            "invalid pubnonce in valid test: {}",
                            base16ct::lower::encode_string(&vectors.public_nonces[i])
                        )
                    })
                })
                .collect();

            // Ensure the aggregated nonce in the test vector is correct
            assert_eq!(&AggNonce::sum(&public_nonces), &aggregated_nonce);

            verify_partial(
                &key_agg_ctx,
                partial_signature,
                &aggregated_nonce,
                signer_pubkey,
                &public_nonces[test_case.signer_index],
                message,
            )
            .expect("failed to verify valid partial signature");

            verify_partial_adaptor(
                &key_agg_ctx,
                partial_adaptor_signature,
                &aggregated_nonce,
                adaptor_point,
                signer_pubkey,
                &public_nonces[test_case.signer_index],
                message,
            )
            .expect("failed to verify valid partial signature");
        }

        // invalid input test case 0: signer's pubkey is not in the key_agg_ctx
        {
            let test_case = vectors.sign_error_test_cases[0].clone();

            let pubkeys: Vec<Point> = test_case
                .key_indices
                .into_iter()
                .map(|i| Point::try_from(&vectors.pubkeys[i]).unwrap())
                .collect();

            let aggnonce_bytes = &vectors.aggregated_nonces[test_case.aggnonce_index];
            let aggregated_nonce = AggNonce::from_bytes(aggnonce_bytes).unwrap();

            let key_agg_ctx =
                KeyAggContext::new(pubkeys).expect("error constructing key aggregation context");

            let message = &vectors.messages[test_case.msg_index];

            assert_eq!(
                sign_partial::<PartialSignature>(
                    &key_agg_ctx,
                    vectors.seckey,
                    secnonce.duplicate(),
                    &aggregated_nonce,
                    message,
                ),
                Err(SigningError::UnknownKey),
                "partial signing should fail for pubkey not in key_agg_ctx",
            );
        }

        // invalid input test case 1: invalid pubkey
        {
            let test_case = &vectors.sign_error_test_cases[1];
            for (signer_index, &key_index) in test_case.key_indices.iter().enumerate() {
                let result = Point::try_from(&vectors.pubkeys[key_index]);
                if signer_index == test_case.error.signer.unwrap() {
                    assert_eq!(
                        result,
                        Err(secp::errors::InvalidPointBytes),
                        "expected invalid signer pubkey"
                    );
                } else {
                    result.expect("expected valid signer pubkey");
                }
            }
        }

        // invalid input test case 2, 3, and 4: invalid aggnonce
        {
            for test_case in vectors.sign_error_test_cases[2..5].iter() {
                let result =
                    AggNonce::from_bytes(&vectors.aggregated_nonces[test_case.aggnonce_index]);

                assert_eq!(
                    result,
                    Err(DecodeError::from(secp::errors::InvalidPointBytes)),
                    "{} - invalid AggNonce should fail to decode",
                    &test_case.comment
                );
            }
        }

        // invalid input test case 5: invalid secnonce
        {
            let test_case = &vectors.sign_error_test_cases[5];
            let result = SecNonce::from_bytes(&vectors.secret_nonces[test_case.secnonce_index]);
            assert_eq!(
                result,
                Err(DecodeError::from(secp::errors::InvalidScalarBytes)),
                "invalid SecNonce should fail to decode"
            );
        }

        // Verification failure test cases 0 and 1: fake signatures
        {
            for test_case in vectors.verify_fail_test_cases[..2].iter() {
                let pubkeys: Vec<Point> = test_case
                    .key_indices
                    .iter()
                    .map(|&i| Point::try_from(&vectors.pubkeys[i]).unwrap())
                    .collect();

                let signer_pubkey = pubkeys[test_case.signer_index];

                let key_agg_ctx = KeyAggContext::new(pubkeys)
                    .expect("error constructing key aggregation context");

                let public_nonces: Vec<PubNonce> = test_case
                    .nonce_indices
                    .iter()
                    .map(|&i| PubNonce::from_bytes(&vectors.public_nonces[i]).unwrap())
                    .collect();

                let aggregated_nonce = AggNonce::sum(&public_nonces);

                let message = &vectors.messages[test_case.msg_index];

                let partial_signature =
                    MaybeScalar::try_from(test_case.partial_signature.as_slice())
                        .expect("unexpected invalid partial signature");

                assert_eq!(
                    verify_partial(
                        &key_agg_ctx,
                        partial_signature,
                        &aggregated_nonce,
                        signer_pubkey,
                        &public_nonces[test_case.signer_index],
                        message,
                    ),
                    Err(VerifyError::BadSignature),
                    "{} - unexpected success while verifying invalid partial signature",
                    test_case.comment,
                );
            }
        }

        // Verification failure test case 2: invalid signature
        {
            let test_case = &vectors.verify_fail_test_cases[2];
            let result = PartialSignature::try_from(test_case.partial_signature.as_slice());
            assert_eq!(
                result,
                Err(secp::errors::InvalidScalarBytes),
                "unexpected valid partial signature"
            );
        }

        for test_case in vectors.verify_error_test_cases.iter() {
            PartialSignature::try_from(test_case.partial_signature.as_slice())
                .expect("verify error test should use a valid partial signature scalar");

            let invalid_signer = test_case
                .error
                .signer
                .expect("verify error test should identify a signer");

            match test_case.error.contrib.as_deref() {
                Some("pubnonce") => {
                    for (signer_index, &nonce_index) in test_case.nonce_indices.iter().enumerate() {
                        let result = PubNonce::from_bytes(&vectors.public_nonces[nonce_index]);
                        if signer_index == invalid_signer {
                            assert_eq!(
                                result,
                                Err(DecodeError::from(secp::errors::InvalidPointBytes)),
                                "{} - expected invalid pubnonce for signer {}",
                                test_case.comment,
                                signer_index,
                            );
                        } else {
                            result.unwrap_or_else(|_| {
                                panic!(
                                    "{} - unexpected pubnonce parsing error for signer {}",
                                    test_case.comment, signer_index
                                )
                            });
                        }
                    }
                }
                Some("pubkey") => {
                    for (signer_index, &key_index) in test_case.key_indices.iter().enumerate() {
                        let result = Point::try_from(&vectors.pubkeys[key_index]);
                        if signer_index == invalid_signer {
                            assert_eq!(
                                result,
                                Err(secp::errors::InvalidPointBytes),
                                "{} - expected invalid pubkey for signer {}",
                                test_case.comment,
                                signer_index,
                            );
                        } else {
                            result.unwrap_or_else(|_| {
                                panic!(
                                    "{} - unexpected pubkey parsing error for signer {}",
                                    test_case.comment, signer_index
                                )
                            });
                        }
                    }
                }
                other => panic!(
                    "{} - unsupported verify error contribution: {:?}",
                    test_case.comment, other
                ),
            }
        }
    }

    #[test]
    fn test_sign_with_tweaks() {
        const TWEAK_VECTORS: &[u8] = include_bytes!("test_vectors/tweak_vectors.json");

        #[derive(serde::Deserialize)]
        struct ValidTweakTestCase {
            key_indices: Vec<usize>,
            nonce_indices: Vec<usize>,
            tweak_indices: Vec<usize>,
            is_xonly: Vec<bool>,
            signer_index: usize,
            #[serde(rename = "expected")]
            partial_signature: MaybeScalar,
        }

        #[derive(serde::Deserialize)]
        struct TweakVectors {
            #[serde(rename = "sk")]
            seckey: Scalar,
            pubkeys: Vec<Point>,

            #[serde(rename = "secnonce")]
            secret_nonces: SecNonce,

            #[serde(rename = "pnonces")]
            public_nonces: Vec<PubNonce>,

            #[serde(rename = "aggnonce")]
            aggregated_nonce: AggNonce,

            #[serde(deserialize_with = "testhex::deserialize_vec")]
            tweaks: Vec<Vec<u8>>,

            #[serde(rename = "msg", deserialize_with = "testhex::deserialize")]
            message: Vec<u8>,

            valid_test_cases: Vec<ValidTweakTestCase>,
        }

        let vectors: TweakVectors =
            serde_json::from_slice(TWEAK_VECTORS).expect("failed to parse test_vectors/tweak.json");

        for test_case in vectors.valid_test_cases {
            let pubkeys: Vec<Point> = test_case
                .key_indices
                .into_iter()
                .map(|i| vectors.pubkeys[i])
                .collect();

            let signer_pubkey = pubkeys[test_case.signer_index];

            let mut key_agg_ctx =
                KeyAggContext::new(pubkeys).expect("error creating key aggregation context");

            key_agg_ctx = test_case
                .tweak_indices
                .into_iter()
                .map(|i| {
                    MaybeScalar::try_from(vectors.tweaks[i].as_slice())
                        .expect("failed to parse valid tweak value")
                })
                .zip(test_case.is_xonly)
                .fold(key_agg_ctx, |ctx, (tweak, is_xonly)| {
                    ctx.with_tweak(tweak, is_xonly).unwrap_or_else(|_| {
                        panic!("failed to tweak key agg context with {:x}", tweak)
                    })
                });

            let partial_signature: PartialSignature = sign_partial(
                &key_agg_ctx,
                vectors.seckey,
                vectors.secret_nonces.duplicate(),
                &vectors.aggregated_nonce,
                &vectors.message,
            )
            .expect("error during partial signing");

            assert_eq!(
                partial_signature, test_case.partial_signature,
                "incorrect tweaked partial signature",
            );

            let public_nonces: Vec<&PubNonce> = test_case
                .nonce_indices
                .into_iter()
                .map(|i| &vectors.public_nonces[i])
                .collect();

            verify_partial(
                &key_agg_ctx,
                partial_signature,
                &vectors.aggregated_nonce,
                signer_pubkey,
                public_nonces[test_case.signer_index],
                &vectors.message,
            )
            .expect("failed to verify valid partial signature");
        }
    }
}
