use super::SessionBatch;
use crate::KeyAggContext;
use secp::{MaybePoint, MaybeScalar};

/// Checks one random linear combination of the given items' verification
/// equations, merging each signer's effective-key terms. A single item is
/// verified directly. An item whose key is outside `group` fails.
#[cfg(feature = "rand")]
pub(super) fn combination_holds<R: rand::RngCore + rand::CryptoRng>(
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
    // find_invalid keeps 2 * items + keys within MAX_BATCH_TERMS; checked
    // anyway, so a caller that bypasses it cannot overflow the capacity.
    let Some(capacity) = items.len().checked_mul(2).and_then(|t| t.checked_add(key_coefficients.len())) else {
        return false;
    };
    let mut terms: Vec<(MaybePoint, MaybeScalar)> = Vec::with_capacity(capacity);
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
