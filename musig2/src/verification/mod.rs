//! Partial-signature verification: one signer at a time, one session as a
//! batch, or many sessions at once.
//!
//! Everything here works on public values and may use variable-time
//! arithmetic. Signers check their own shares with constant-time arithmetic
//! in [`crate::signing`] instead.

#[cfg(feature = "rand")]
mod combination;
mod context;
#[cfg(feature = "rand")]
mod cross_session;
#[cfg(feature = "rand")]
mod fault;

pub(crate) use context::SessionValues;
pub use context::SessionVerificationContext;

/// The most terms one batch combination holds. A batch whose combination
/// would be larger is checked in chunks (see
/// [`SessionVerificationContext::verify_batch`]), which bounds the memory of
/// one check. Measured with `benches/batch_memory.rs` for 100 signers, the
/// peak heap stops growing at about 20 MiB on P-521 and 4 MiB on secp256k1
/// once a batch passes this size. Chunking changes the cost only slightly:
/// each chunk adds one `s * G` and its own key terms.
pub const MAX_BATCH_TERMS: usize = 1 << 15;
#[cfg(feature = "rand")]
pub use cross_session::{
    verify_batch_across_sessions, verify_complete_committees_across_sessions, SessionBatch,
};

use crate::errors::VerifyError;
use crate::{AggNonce, KeyAggContext, PartialSignature, PubNonce};
use secp::{MaybePoint, Point};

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
    SessionVerificationContext::new(key_agg_ctx, aggregated_nonce, adaptor_point, message)?.verify(
        partial_signature,
        individual_pubkey,
        individual_pubnonce,
    )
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
