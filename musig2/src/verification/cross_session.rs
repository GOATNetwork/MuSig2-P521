use super::context::{sorted_committee, CommitteeMismatch};
use super::{fault::find_invalid, SessionVerificationContext};
use crate::{PartialSignature, PubNonce};
use secp::Point;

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
/// come from a [`KeyAggContext`](crate::KeyAggContext) with the same ordered keys.
///
/// When the batch fails, the failing partial signatures are found by
/// bisection, each check with fresh weights. A failing batch proves that it
/// holds at least one invalid partial signature, so when the left half of a
/// failing set passes, the right half is known to fail without a check of its
/// own. A set of one is checked on its own, so every reported item fails
/// individual verification, even after a batch false accept (probability
/// about `2^-256` per check), which is detected and answered by checking
/// the chunk item by item. `k` invalid partial signatures among `n` cost
/// about `k·log2(n)` batch checks of shrinking size plus up to `k`
/// individual checks.
/// [`CrossSessionVerifyError::Invalid`](crate::errors::CrossSessionVerifyError::Invalid) lists the failing `(session,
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

/// [`verify_batch_across_sessions`] for a coordinator about to aggregate
/// every session: first checks that each session's batch is exactly that
/// session's committee, as
/// [`SessionVerificationContext::verify_complete_committee`] does for one
/// session, then verifies all sessions as one batch.
///
/// Fails with [`CrossSessionVerifyError::NotCommittee`] or
/// [`CrossSessionVerifyError::NonceMismatch`](crate::errors::CrossSessionVerifyError::NonceMismatch)
/// naming the first such session, before any curve arithmetic. The group's
/// sorted keys are computed once for all sessions.
///
/// [`CrossSessionVerifyError::NotCommittee`]: crate::errors::CrossSessionVerifyError::NotCommittee
#[cfg(feature = "rand")]
pub fn verify_complete_committees_across_sessions<R: rand::RngCore + rand::CryptoRng>(
    rng: &mut R,
    sessions: &[SessionBatch<'_>],
) -> Result<(), crate::errors::CrossSessionVerifyError> {
    use crate::errors::CrossSessionVerifyError as E;

    let first = sessions.first().ok_or(E::Empty)?;
    let committee = sorted_committee(first.context.key_agg_ctx);
    for (j, session) in sessions.iter().enumerate() {
        let n = session.partial_signatures.len();
        if session.pubkeys.len() != n || session.pubnonces.len() != n {
            return Err(E::LengthMismatch(j));
        }
        match session.context.committee_mismatch(&committee, session.pubkeys, session.pubnonces) {
            Some(CommitteeMismatch::Keys) => return Err(E::NotCommittee(j)),
            Some(CommitteeMismatch::Nonces) => return Err(E::NonceMismatch(j)),
            None => {}
        }
    }
    verify_batch_across_sessions(rng, sessions)
}
