use crate::errors::SigningError;
use crate::{AggNonce, KeyAggContext, Keypair, PubNonce, SecNonce};

use secp::{MaybePoint, MaybeScalar, Point, Scalar, G};

/// The size of a serialized partial signature in bytes.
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
    let pubnonce = secnonce.public_nonce();
    sign_partial_with_pubnonce(
        key_agg_ctx,
        seckey,
        secnonce,
        &pubnonce,
        aggregated_nonce,
        adaptor_point,
        message,
    )
}

/// [`sign_partial_adaptor`] for a caller that keeps the public nonce of
/// `secnonce`, as `FirstRound` does, so that it is not computed again. The
/// self-check then tests the share against that nonce.
pub(crate) fn sign_partial_with_pubnonce<T: From<PartialSignature>>(
    key_agg_ctx: &KeyAggContext,
    seckey: impl Into<Keypair>,
    secnonce: SecNonce,
    pubnonce: &PubNonce,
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

    let (b, final_nonce) = aggregated_nonce
        .checked_session_nonce(aggregated_pubkey, &message)
        .ok_or(SigningError::InvalidAggregatedNonce)?;
    // Infinity has no encoding: its zero bytes are the finite point x = 0,
    // so it must not reach the challenge hash.
    let adapted_nonce = (final_nonce + adaptor_point)
        .into_option()
        .ok_or(SigningError::InfiniteAdaptedNonce)?;

    let d = seckey;

    let nonce_x_bytes = crate::curve::encode(adapted_nonce);
    let e: MaybeScalar = compute_challenge_hash_tweak(&nonce_x_bytes, &aggregated_pubkey, &message);

    // k = k1 + b*k2
    let secnonce_sum = secnonce.k1 + b * secnonce.k2;

    // s = k + e*a*d
    let partial_signature = secnonce_sum + (e * key_coeff * d);

    // Self-verify, with `s * G` in constant time. `s` stays secret until it
    // is returned: if this check fails, for example after a fault, the faulty
    // `s` is discarded, and the variable-time verifier would already have
    // leaked its timing. The other side of the equation is public.
    //
    // s * G == (R1 + b * R2) + e * a * P
    if !self_check(key_agg_ctx, partial_signature, pubkey, pubnonce, b, e) {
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

/// The partial signature check, for a signer checking its own share before
/// releasing it:
///
/// `s * G == (R1 + b * R2) + e * a * P`
///
/// Only `s` is secret, so only `s * G` takes constant-time arithmetic. The
/// right side has public inputs only: the signer's public nonce, the
/// coefficients `b` and `e`, and the effective key.
fn self_check(
    key_agg_ctx: &KeyAggContext,
    partial_signature: MaybeScalar,
    pubkey: Point,
    pubnonce: &PubNonce,
    b: MaybeScalar,
    e: MaybeScalar,
) -> bool {
    let Some(effective_pubkey) = key_agg_ctx.effective_pubkey::<MaybePoint>(pubkey) else {
        return false;
    };
    let expected = MaybePoint::lincomb_vartime([
        (MaybePoint::from(pubnonce.R1), MaybeScalar::one()),
        (MaybePoint::from(pubnonce.R2), b),
        (effective_pubkey, e),
    ]);
    partial_signature * G == expected
}

#[cfg(all(test, feature = "rand"))]
mod self_check_tests {
    use super::*;

    #[test]
    fn self_check_rejects_a_faulty_share() {
        let mut rng = rand::thread_rng();
        let keypairs: Vec<Keypair> = (0..3)
            .map(|_| Keypair::new(Scalar::random(&mut rng)))
            .collect();
        let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
        let ctx = KeyAggContext::new(pubkeys.clone()).unwrap();
        let message = b"self check";
        let secnonces: Vec<SecNonce> = keypairs
            .iter()
            .map(|kp| SecNonce::build_with_seckey(&mut rng, *kp).build())
            .collect();
        let pubnonces: Vec<PubNonce> = secnonces.iter().map(|n| n.public_nonce()).collect();
        let aggnonce = AggNonce::sum(pubnonces.iter());

        let b: MaybeScalar = aggnonce.nonce_coefficient(ctx.pubkey, message);
        let adapted_nonce = MaybePoint::from(aggnonce.checked_final_nonce(b).unwrap());
        let e: MaybeScalar = compute_challenge_hash_tweak(
            &crate::curve::encode(adapted_nonce),
            &ctx.pubkey,
            message,
        );

        let s: PartialSignature = sign_partial(
            &ctx,
            keypairs[0],
            secnonces.into_iter().next().unwrap(),
            &aggnonce,
            message,
        )
        .unwrap();
        assert!(self_check(&ctx, s, pubkeys[0], &pubnonces[0], b, e));
        assert!(!self_check(
            &ctx,
            s + MaybeScalar::one(),
            pubkeys[0],
            &pubnonces[0],
            b,
            e
        ));
        assert!(!self_check(&ctx, s, pubkeys[1], &pubnonces[0], b, e));
        assert!(!self_check(&ctx, s, pubkeys[0], &pubnonces[1], b, e));
        let stranger = Scalar::random(&mut rng) * G;
        assert!(!self_check(&ctx, s, stranger, &pubnonces[0], b, e));
    }

    #[test]
    fn kept_public_nonce_is_checked() {
        let mut rng = rand::thread_rng();
        let keypairs: Vec<Keypair> = (0..2)
            .map(|_| Keypair::new(Scalar::random(&mut rng)))
            .collect();
        let ctx = KeyAggContext::new(keypairs.iter().map(|kp| kp.pubkey())).unwrap();
        let message = b"kept nonce";
        let mut secnonces: Vec<SecNonce> = keypairs
            .iter()
            .map(|kp| SecNonce::build_with_seckey(&mut rng, *kp).build())
            .collect();
        let pubnonces: Vec<PubNonce> = secnonces.iter().map(|n| n.public_nonce()).collect();
        let aggnonce = AggNonce::sum(pubnonces.iter());
        let ours = secnonces.remove(0);
        let wrong = sign_partial_with_pubnonce::<PartialSignature>(
            &ctx,
            keypairs[0],
            ours.duplicate(),
            &pubnonces[1],
            &aggnonce,
            MaybePoint::Infinity,
            message,
        );
        assert_eq!(wrong, Err(SigningError::SelfVerifyFail));
        let kept: PartialSignature = sign_partial_with_pubnonce(
            &ctx,
            keypairs[0],
            ours.duplicate(),
            &pubnonces[0],
            &aggnonce,
            MaybePoint::Infinity,
            message,
        )
        .unwrap();
        let fresh: PartialSignature =
            sign_partial(&ctx, keypairs[0], ours, &aggnonce, message).unwrap();
        assert_eq!(kept, fresh);
    }
}
