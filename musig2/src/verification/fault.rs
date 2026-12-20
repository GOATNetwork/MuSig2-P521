use super::{combination::combination_holds, SessionBatch};
use crate::KeyAggContext;

/// Returns the invalid `(session, position)` items, in order, checking the
/// whole set first and bisecting only if it fails.
///
/// A combination of `k` items over a group of `N` signers has up to
/// `2k + N` terms. Sets larger than [`MAX_BATCH_TERMS`](super::MAX_BATCH_TERMS)
/// allow are checked in consecutive chunks that fit, each bisected on its
/// own if it fails, so memory stays bounded whatever the batch size. The
/// result is the same as one combination over the whole set.
#[cfg(feature = "rand")]
pub(super) fn find_invalid<R: rand::RngCore + rand::CryptoRng>(
    rng: &mut R,
    sessions: &[SessionBatch<'_>],
    group: &KeyAggContext,
    items: impl IntoIterator<Item = (usize, usize)>,
) -> Vec<(usize, usize)> {
    find_invalid_within(rng, sessions, group, items, super::MAX_BATCH_TERMS)
}

#[cfg(feature = "rand")]
fn find_invalid_within<R: rand::RngCore + rand::CryptoRng>(
    rng: &mut R,
    sessions: &[SessionBatch<'_>],
    group: &KeyAggContext,
    items: impl IntoIterator<Item = (usize, usize)>,
    max_terms: usize,
) -> Vec<(usize, usize)> {
    // Items are taken one chunk at a time, so the index memory is one chunk,
    // not one entry per partial signature in the whole batch.
    let size = chunk_items(group.effective_pubkeys.len(), max_terms);
    let mut items = items.into_iter();
    let mut chunk: Vec<(usize, usize)> = Vec::with_capacity(size.min(items.size_hint().0.max(1)));
    let mut invalid = Vec::new();
    loop {
        chunk.clear();
        chunk.extend(items.by_ref().take(size));
        if chunk.is_empty() {
            break;
        }
        let mut found = Vec::new();
        let mut false_accept = false;
        bisect(
            rng,
            sessions,
            group,
            &chunk,
            false,
            &mut found,
            &mut false_accept,
        );
        if false_accept {
            // A passing sibling check was a false accept (probability about
            // 2^-256), so the inference behind some known-to-fail set is
            // wrong. Check the chunk item by item.
            invalid.extend(
                chunk
                    .iter()
                    .copied()
                    .filter(|&item| !verifies(sessions, item)),
            );
        } else {
            invalid.extend(found);
        }
    }
    invalid
}

/// Individual verification of one item.
#[cfg(feature = "rand")]
fn verifies(sessions: &[SessionBatch<'_>], (j, i): (usize, usize)) -> bool {
    let s = &sessions[j];
    s.context
        .verify(s.partial_signatures[i], s.pubkeys[i], &s.pubnonces[i])
        .is_ok()
}

/// The most items whose combination has at most `max_terms` terms, given
/// `group_len` merged key terms; at least one.
#[cfg(feature = "rand")]
fn chunk_items(group_len: usize, max_terms: usize) -> usize {
    (max_terms.saturating_sub(group_len) / 2).max(1)
}

/// Every item it reports failed individual verification: a set of one is
/// checked on its own, either by `combination_holds`, which verifies a single
/// item directly, or, when it is only known to fail because its sibling
/// passed, by an explicit check here. That keeps the report deterministic
/// even if a batch check falsely accepts. Such a false accept shows up as a
/// known-to-fail item that verifies, and sets `false_accept`.
#[cfg(feature = "rand")]
fn bisect<R: rand::RngCore + rand::CryptoRng>(
    rng: &mut R,
    sessions: &[SessionBatch<'_>],
    group: &KeyAggContext,
    items: &[(usize, usize)],
    known_to_fail: bool,
    invalid: &mut Vec<(usize, usize)>,
    false_accept: &mut bool,
) {
    if !known_to_fail && combination_holds(rng, sessions, group, items) {
        return;
    }
    if items.len() == 1 {
        if known_to_fail && verifies(sessions, items[0]) {
            *false_accept = true;
        } else {
            invalid.push(items[0]);
        }
        return;
    }
    let (left, right) = items.split_at(items.len() / 2);
    if combination_holds(rng, sessions, group, left) {
        bisect(rng, sessions, group, right, true, invalid, false_accept);
    } else {
        bisect(rng, sessions, group, left, true, invalid, false_accept);
        bisect(rng, sessions, group, right, false, invalid, false_accept);
    }
}

#[cfg(all(test, feature = "rand"))]
mod tests {
    use super::*;
    use crate::{adaptor, AggNonce, Keypair, PubNonce, SecNonce, SessionVerificationContext};
    use secp::{MaybePoint, MaybeScalar, Point, Scalar};

    /// A false accept leaves a valid item known to fail: bisection flags it
    /// instead of reporting it. Simulated by marking an all-valid set as
    /// known to fail.
    #[test]
    fn a_valid_item_inferred_to_fail_is_not_reported() {
        let mut rng = rand::thread_rng();
        let keypairs: Vec<Keypair> = (0..4)
            .map(|_| Keypair::new(Scalar::random(&mut rng)))
            .collect();
        let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
        let group = crate::KeyAggContext::new(pubkeys.clone()).unwrap();
        let secnonces: Vec<SecNonce> = keypairs
            .iter()
            .map(|kp| SecNonce::build_with_seckey(&mut rng, *kp).build())
            .collect();
        let pubnonces: Vec<PubNonce> = secnonces.iter().map(|n| n.public_nonce()).collect();
        let aggnonce = AggNonce::sum(pubnonces.iter());
        let psigs: Vec<MaybeScalar> = keypairs
            .iter()
            .zip(secnonces)
            .map(|(kp, n)| {
                adaptor::sign_partial(&group, *kp, n, &aggnonce, MaybePoint::Infinity, b"m")
                    .unwrap()
            })
            .collect();
        let context =
            SessionVerificationContext::new(&group, &aggnonce, MaybePoint::Infinity, b"m").unwrap();
        let sessions = [SessionBatch {
            context: &context,
            partial_signatures: &psigs,
            pubkeys: &pubkeys,
            pubnonces: &pubnonces,
        }];
        let items: Vec<(usize, usize)> = (0..4).map(|i| (0, i)).collect();

        let mut invalid = Vec::new();
        let mut false_accept = false;
        bisect(
            &mut rng,
            &sessions,
            &group,
            &items,
            true,
            &mut invalid,
            &mut false_accept,
        );
        assert!(invalid.is_empty());
        assert!(false_accept);
        assert!(find_invalid(&mut rng, &sessions, &group, items.iter().copied()).is_empty());
    }

    #[test]
    fn chunk_sizes() {
        assert_eq!(chunk_items(100, 1 << 15), (32768 - 100) / 2);
        assert_eq!(chunk_items(100, 300), 100);
        assert_eq!(chunk_items(100, 101), 1);
        assert_eq!(chunk_items(100, 50), 1);
        assert_eq!(chunk_items(usize::MAX, 10), 1);
    }

    #[test]
    fn chunked_search_matches_the_unchunked_one() {
        let mut rng = rand::thread_rng();
        let keypairs: Vec<Keypair> = (0..5)
            .map(|_| Keypair::new(Scalar::random(&mut rng)))
            .collect();
        let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
        let group = crate::KeyAggContext::new(pubkeys.clone()).unwrap();
        let mut sessions_data = Vec::new();
        for j in 0..3u8 {
            let message = [j; 4];
            let secnonces: Vec<SecNonce> = keypairs
                .iter()
                .map(|kp| SecNonce::build_with_seckey(&mut rng, *kp).build())
                .collect();
            let pubnonces: Vec<PubNonce> = secnonces.iter().map(|n| n.public_nonce()).collect();
            let aggnonce = AggNonce::sum(pubnonces.iter());
            let mut psigs: Vec<MaybeScalar> = keypairs
                .iter()
                .zip(secnonces)
                .map(|(kp, n)| {
                    adaptor::sign_partial(&group, *kp, n, &aggnonce, MaybePoint::Infinity, message)
                        .unwrap()
                })
                .collect();
            if j == 1 {
                psigs[2] = psigs[2] + MaybeScalar::one();
            }
            sessions_data.push((message, aggnonce, pubnonces, psigs));
        }
        let contexts: Vec<SessionVerificationContext<'_>> = sessions_data
            .iter()
            .map(|(m, a, _, _)| {
                SessionVerificationContext::new(&group, a, MaybePoint::Infinity, m).unwrap()
            })
            .collect();
        let sessions: Vec<SessionBatch<'_>> = sessions_data
            .iter()
            .zip(&contexts)
            .map(|((_, _, pubnonces, psigs), context)| SessionBatch {
                context,
                partial_signatures: psigs,
                pubkeys: &pubkeys,
                pubnonces,
            })
            .collect();
        let items: Vec<(usize, usize)> = (0..3).flat_map(|j| (0..5).map(move |i| (j, i))).collect();
        // 15 items over 5 keys: one combination needs 35 terms.
        for max_terms in [35, 34, 15, 9, 7, 1] {
            assert_eq!(
                find_invalid_within(
                    &mut rng,
                    &sessions,
                    &group,
                    items.iter().copied(),
                    max_terms
                ),
                vec![(1, 2)],
                "max_terms {max_terms}"
            );
        }
        let valid: Vec<(usize, usize)> = items.iter().copied().filter(|&(j, _)| j != 1).collect();
        for max_terms in [25, 9, 1] {
            assert!(find_invalid_within(
                &mut rng,
                &sessions,
                &group,
                valid.iter().copied(),
                max_terms
            )
            .is_empty());
        }
    }
}
