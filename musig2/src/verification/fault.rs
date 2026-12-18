use super::{combination::combination_holds, SessionBatch};
use crate::KeyAggContext;

/// Returns the invalid `(session, position)` items, in order, checking the
/// whole set first and bisecting only if it fails.
#[cfg(feature = "rand")]
pub(super) fn find_invalid<R: rand::RngCore + rand::CryptoRng>(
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
