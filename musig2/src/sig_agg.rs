use secp::{MaybePoint, MaybeScalar, G};

use crate::errors::VerifyError;
use crate::{
    compute_challenge_hash_tweak, AdaptorSignature, AggNonce, KeyAggContext, LiftedSignature,
    PartialSignature,
};

/// Aggregate a collection of partial adaptor signatures together into a final
/// adaptor signature on a given `message`, under the aggregated public key in
/// `key_agg_ctx`.
///
/// The resulting signature will not be valid unless adapted with the discrete log
/// of the `adaptor_point`.
///
/// Returns an error if the resulting signature would not be valid.
pub fn aggregate_partial_adaptor_signatures<S: Into<PartialSignature>>(
    key_agg_ctx: &KeyAggContext,
    aggregated_nonce: &AggNonce,
    adaptor_point: impl Into<MaybePoint>,
    partial_signatures: impl IntoIterator<Item = S>,
    message: impl AsRef<[u8]>,
) -> Result<AdaptorSignature, VerifyError> {
    let adaptor_point: MaybePoint = adaptor_point.into();
    let aggregated_pubkey = key_agg_ctx.pubkey;

    let (_, final_nonce) = aggregated_nonce
        .checked_session_nonce(aggregated_pubkey, &message)
        .ok_or(VerifyError::BadSignature)?;
    // An adapted nonce at infinity has no encoding to hash; see
    // `SessionValues::new`.
    let adapted_nonce = (final_nonce + adaptor_point)
        .into_option()
        .ok_or(VerifyError::BadSignature)?;
    let nonce_x_bytes = crate::curve::encode(adapted_nonce);
    let e: MaybeScalar = compute_challenge_hash_tweak(&nonce_x_bytes, &aggregated_pubkey, &message);

    let aggregated_signature = partial_signatures
        .into_iter()
        .map(|sig| sig.into())
        .sum::<PartialSignature>()
        + (e * key_agg_ctx.tweak_acc).negate_if(crate::curve::parity(&aggregated_pubkey));

    let effective_nonce = if bool::from(crate::curve::parity(&adapted_nonce)) {
        -final_nonce
    } else {
        final_nonce
    };

    // Ensure the signature will verify as valid.
    if aggregated_signature * G
        != effective_nonce + e * crate::curve::signing_key(aggregated_pubkey)
    {
        return Err(VerifyError::BadSignature);
    }

    let adaptor_sig = AdaptorSignature {
        R: MaybePoint::Valid(final_nonce),
        s: aggregated_signature,
    };
    Ok(adaptor_sig)
}

/// Aggregate a collection of partial signatures together into a final
/// signature on a given `message`, valid under the aggregated public
/// key in `key_agg_ctx`.
///
/// Returns an error if the resulting signature would not be valid.
pub fn aggregate_partial_signatures<S, T>(
    key_agg_ctx: &KeyAggContext,
    aggregated_nonce: &AggNonce,
    partial_signatures: impl IntoIterator<Item = S>,
    message: impl AsRef<[u8]>,
) -> Result<T, VerifyError>
where
    S: Into<PartialSignature>,
    T: From<LiftedSignature>,
{
    let sig = aggregate_partial_adaptor_signatures(
        key_agg_ctx,
        aggregated_nonce,
        MaybePoint::Infinity,
        partial_signatures,
        message,
    )?
    .adapt(MaybeScalar::Zero)
    .map(T::from)
    .expect("aggregating with empty adaptor should never result in an adaptor failure");

    Ok(sig)
}
