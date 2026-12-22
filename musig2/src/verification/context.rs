#[cfg(feature = "rand")]
use super::{fault::find_invalid, SessionBatch};
#[cfg(feature = "rand")]
use crate::errors::BatchVerifyError;
use crate::errors::VerifyError;
use crate::{compute_challenge_hash_tweak, AggNonce, KeyAggContext, PartialSignature, PubNonce};
use secp::{MaybePoint, MaybeScalar, Point};

/// The public values one signing session's partial signatures share,
/// owned and free of borrows, so that a longer-lived state such as
/// [`SecondRound`](crate::SecondRound) can keep them next to its
/// [`KeyAggContext`].
#[derive(Clone, Debug)]
pub(crate) struct SessionValues {
    #[cfg(feature = "rand")]
    pub(crate) aggregated_nonce: AggNonce,
    pub(crate) b: MaybeScalar,
    pub(crate) e: MaybeScalar,
    pub(crate) nonce_parity: subtle::Choice,
    pub(crate) challenge_parity: subtle::Choice,
}

impl SessionValues {
    /// See [`SessionVerificationContext::new`].
    pub(crate) fn new(
        key_agg_ctx: &KeyAggContext,
        aggregated_nonce: &AggNonce,
        adaptor_point: impl Into<MaybePoint>,
        message: impl AsRef<[u8]>,
    ) -> Result<Self, VerifyError> {
        let aggregated_pubkey = key_agg_ctx.pubkey;
        let message = message.as_ref();

        let (b, final_nonce) = aggregated_nonce
            .checked_session_nonce(aggregated_pubkey, message)
            .ok_or(VerifyError::BadSignature)?;
        // Infinity serializes as 66 zero bytes, which also encode the finite
        // point with `x = 0`. Hashing it would give a challenge that does not
        // depend on the adaptor point, for a session no signature can
        // complete.
        let adapted_nonce = (final_nonce + adaptor_point.into())
            .into_option()
            .ok_or(VerifyError::BadSignature)?;

        let nonce_x_bytes = crate::curve::encode(adapted_nonce);
        let e: MaybeScalar =
            compute_challenge_hash_tweak(&nonce_x_bytes, &aggregated_pubkey, message);

        Ok(SessionValues {
            #[cfg(feature = "rand")]
            aggregated_nonce: aggregated_nonce.clone(),
            b,
            e,
            nonce_parity: crate::curve::parity(&adapted_nonce),
            challenge_parity: crate::curve::parity(&aggregated_pubkey) ^ key_agg_ctx.parity_acc,
        })
    }

    /// See [`SessionVerificationContext::verify`]. `key_agg_ctx` must be the
    /// one these values were computed with.
    pub(crate) fn verify(
        &self,
        key_agg_ctx: &KeyAggContext,
        partial_signature: impl Into<PartialSignature>,
        individual_pubkey: impl Into<Point>,
        individual_pubnonce: &PubNonce,
    ) -> Result<(), VerifyError> {
        let partial_signature: MaybeScalar = partial_signature.into();

        // As a side-effect, looking up the cached effective key also confirms
        // the individual key is indeed part of the aggregated key.
        let effective_pubkey: MaybePoint = key_agg_ctx
            .effective_pubkey(individual_pubkey)
            .ok_or(VerifyError::UnknownKey)?;

        // s * G == ±(R1 + b * R2) + ±(g * gacc * e * a * P)
        //
        // Every input is public, so this uses variable-time arithmetic: s * G
        // from the generator table, and the right side as one linear
        // combination. Negate the points rather than the scalars, so that a
        // short challenge stays short.
        let rhs = MaybePoint::lincomb_vartime([
            (
                MaybePoint::from(individual_pubnonce.R1).negate_if(self.nonce_parity),
                MaybeScalar::one(),
            ),
            (
                MaybePoint::from(individual_pubnonce.R2).negate_if(self.nonce_parity),
                self.b,
            ),
            (effective_pubkey.negate_if(self.challenge_parity), self.e),
        ]);

        if partial_signature.base_point_mul_vartime() != rhs {
            return Err(VerifyError::BadSignature);
        }

        Ok(())
    }
}

/// The public values that every partial signature in one signing session
/// shares: the nonce coefficient `b`, the final nonce, the challenge `e` and
/// both parities.
///
/// [`verify_partial`](super::verify_partial) and [`verify_partial_adaptor`](super::verify_partial_adaptor) recompute these for
/// every call, which costs a hash, a scalar multiplication and a second hash
/// per signer. A coordinator checking all signers' partial signatures can
/// compute them once with [`SessionVerificationContext::new`] and then call
/// [`SessionVerificationContext::verify`] for each signer. Both paths give the
/// same result. [`SecondRound`](crate::SecondRound) does this itself.
#[derive(Clone)]
pub struct SessionVerificationContext<'a> {
    pub(super) key_agg_ctx: &'a KeyAggContext,
    pub(super) values: SessionValues,
}

impl<'a> SessionVerificationContext<'a> {
    /// Computes the shared values of a signing session. Pass
    /// [`MaybePoint::Infinity`] as `adaptor_point` for a session without an
    /// adaptor.
    ///
    /// Returns an error if the aggregated nonce is invalid, which on P-521
    /// includes any of `R1`, `R2` or the final nonce at infinity, or if the
    /// final nonce plus the adaptor point is infinity.
    pub fn new(
        key_agg_ctx: &'a KeyAggContext,
        aggregated_nonce: &AggNonce,
        adaptor_point: impl Into<MaybePoint>,
        message: impl AsRef<[u8]>,
    ) -> Result<Self, VerifyError> {
        let values = SessionValues::new(key_agg_ctx, aggregated_nonce, adaptor_point, message)?;
        Ok(SessionVerificationContext {
            key_agg_ctx,
            values,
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
        self.values.verify(
            self.key_agg_ctx,
            partial_signature,
            individual_pubkey,
            individual_pubnonce,
        )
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
    /// bisection (see [`verify_batch_across_sessions`](super::verify_batch_across_sessions)), and
    /// [`BatchVerifyError::Invalid`] lists their positions, so a faulty signer
    /// can be identified. A single partial signature is verified directly.
    /// A batch whose combination would exceed
    /// [`MAX_BATCH_TERMS`](super::MAX_BATCH_TERMS) terms is checked in chunks,
    /// which bounds memory and gives the same result.
    ///
    /// This checks only the partial signatures given. Before aggregating, use
    /// [`verify_complete_committee`](Self::verify_complete_committee), which
    /// also checks that they are the whole committee.
    ///
    /// The weights must be unpredictable to the signers: `rng` must be a
    /// CSPRNG the signers cannot observe or seed. A signer who knows the
    /// weights in advance can craft invalid shares that cancel.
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
        let session = [SessionBatch {
            context: self,
            partial_signatures,
            pubkeys,
            pubnonces,
        }];
        let invalid = find_invalid(rng, &session, self.key_agg_ctx, (0..n).map(|i| (0, i)));
        if invalid.is_empty() {
            Ok(())
        } else {
            Err(BatchVerifyError::Invalid(
                invalid.into_iter().map(|(_, i)| i).collect(),
            ))
        }
    }

    /// [`verify_batch`](Self::verify_batch) for a coordinator about to
    /// aggregate: first checks that the batch is exactly this session's
    /// committee, then verifies it.
    ///
    /// `verify_batch` checks each partial signature it is given, but not that
    /// the given set is complete. A batch that leaves out a signer, or repeats
    /// one, can pass and still aggregate to an invalid signature. Here
    ///
    /// - `pubkeys` must be the group's ordered keys, each exactly once (in any
    ///   order; a key listed twice in the group must appear twice), and
    /// - the public nonces must sum to the aggregated nonce this context was
    ///   built from,
    ///
    /// or the call fails with [`BatchVerifyError::NotCommittee`] or
    /// [`BatchVerifyError::NonceMismatch`] before any curve arithmetic.
    #[cfg(feature = "rand")]
    pub fn verify_complete_committee<R: rand::RngCore + rand::CryptoRng>(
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
        match self.committee_mismatch(&sorted_committee(self.key_agg_ctx), pubkeys, pubnonces) {
            Some(CommitteeMismatch::Keys) => return Err(BatchVerifyError::NotCommittee),
            Some(CommitteeMismatch::Nonces) => return Err(BatchVerifyError::NonceMismatch),
            None => {}
        }
        self.verify_batch(rng, partial_signatures, pubkeys, pubnonces)
    }
}

/// Why a batch is not a session's complete committee.
#[cfg(feature = "rand")]
pub(super) enum CommitteeMismatch {
    /// The keys are not the group's ordered keys, each exactly once.
    Keys,
    /// The public nonces do not sum to the session's aggregated nonce.
    Nonces,
}

/// The group's ordered keys, sorted, for comparing as a multiset.
#[cfg(feature = "rand")]
pub(super) fn sorted_committee(key_agg_ctx: &KeyAggContext) -> Vec<Point> {
    let mut keys = key_agg_ctx.ordered_pubkeys.clone();
    keys.sort_unstable();
    keys
}

#[cfg(feature = "rand")]
impl SessionVerificationContext<'_> {
    /// Checks, without curve arithmetic, that `pubkeys` are `sorted_committee`
    /// as a multiset and that `pubnonces` sum to this session's aggregated
    /// nonce. The lists must have equal lengths.
    pub(super) fn committee_mismatch(
        &self,
        sorted_committee: &[Point],
        pubkeys: &[Point],
        pubnonces: &[PubNonce],
    ) -> Option<CommitteeMismatch> {
        let mut given = pubkeys.to_vec();
        given.sort_unstable();
        if given != sorted_committee {
            return Some(CommitteeMismatch::Keys);
        }
        if AggNonce::sum(pubnonces) != self.values.aggregated_nonce {
            return Some(CommitteeMismatch::Nonces);
        }
        None
    }
}
