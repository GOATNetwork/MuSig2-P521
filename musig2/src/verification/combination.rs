use super::SessionBatch;
use crate::KeyAggContext;
use secp::{MaybePoint, MaybeScalar};

/// From this many items of one session, [`combination_holds`] uses the
/// factored form. Below it, one small merged MSM beats three MSMs plus the
/// final combination. Measured on P-521 (`factored_vs_merged_timing`):
/// factored/merged time is 1.78 at 2 signers, 1.15 at 5, 0.90 at 10, and
/// 0.67 to 0.85 from 20 to 1024 signers, with no crossover at the Pippenger
/// threshold.
#[cfg(feature = "rand")]
const FACTORED_MIN_ITEMS: usize = 8;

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
        return s
            .context
            .verify(s.partial_signatures[i], s.pubkeys[i], &s.pubnonces[i])
            .is_ok();
    }

    if let Some(&(first, _)) = items.first() {
        if items.len() >= FACTORED_MIN_ITEMS && items.iter().all(|&(j, _)| j == first) {
            return session_combination_holds(rng, &sessions[first], group, items);
        }
    }
    merged_combination_holds(rng, sessions, group, items)
}

/// [`combination_holds`] for items from several sessions: each signer's
/// key terms merge into one `c_i A_i` with `c_i = Σ_j ρ_ij (±e_j)`.
#[cfg(feature = "rand")]
fn merged_combination_holds<R: rand::RngCore + rand::CryptoRng>(
    rng: &mut R,
    sessions: &[SessionBatch<'_>],
    group: &KeyAggContext,
    items: &[(usize, usize)],
) -> bool {
    let mut lhs = MaybeScalar::Zero;
    let mut key_coefficients = vec![MaybeScalar::Zero; group.effective_pubkeys.len()];
    // find_invalid keeps 2 * items + keys within MAX_BATCH_TERMS; checked
    // anyway, so a caller that bypasses it cannot overflow the capacity.
    let Some(capacity) = items
        .len()
        .checked_mul(2)
        .and_then(|t| t.checked_add(key_coefficients.len()))
    else {
        return false;
    };
    let mut terms: Vec<(MaybePoint, MaybeScalar)> = Vec::with_capacity(capacity);
    for (k, &(j, i)) in items.iter().enumerate() {
        let session = &sessions[j];
        let ctx = session.context;
        let Some(index) = group.pubkey_index(session.pubkeys[i]) else {
            return false;
        };
        let weight = if k == 0 {
            MaybeScalar::one()
        } else {
            batch_weight(rng)
        };
        lhs += weight * MaybeScalar::from(session.partial_signatures[i]);
        let nonce = &session.pubnonces[i];
        terms.push((
            MaybePoint::from(nonce.R1).negate_if(ctx.values.nonce_parity),
            weight,
        ));
        terms.push((
            MaybePoint::from(nonce.R2).negate_if(ctx.values.nonce_parity),
            weight * ctx.values.b,
        ));
        key_coefficients[index] += weight * ctx.values.e.negate_if(ctx.values.challenge_parity);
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

/// [`combination_holds`] for items of one session, with the session's
/// shared scalars factored out:
///
/// ```text
/// (Σ ρ_i s_i) G == X + b Y ± e Z,   X = Σ ρ_i R1_i,  Y = Σ ρ_i R2_i,  Z = Σ ρ_i A_i
/// ```
///
/// (each nonce point negated as in [`SessionVerificationContext::verify`](super::SessionVerificationContext::verify)).
/// This is the same linear combination as the unfactored form, so it accepts
/// exactly the same batches, but every per-signer scalar is a 256-bit weight,
/// instead of `ρ_i b` and `ρ_i e`, which are full width. Only `b Y` and `e Z`
/// remain wide, once per session, and with libp521 Draft 5's 256-bit
/// challenge `e Z` is short too. Repeated keys in `group` are merged into
/// one `Z` term each.
#[cfg(feature = "rand")]
fn session_combination_holds<R: rand::RngCore + rand::CryptoRng>(
    rng: &mut R,
    session: &SessionBatch<'_>,
    group: &KeyAggContext,
    items: &[(usize, usize)],
) -> bool {
    let ctx = session.context;
    let mut lhs = MaybeScalar::Zero;
    let mut key_weights = vec![MaybeScalar::Zero; group.effective_pubkeys.len()];
    let mut r1: Vec<(MaybePoint, MaybeScalar)> = Vec::with_capacity(items.len());
    let mut r2: Vec<(MaybePoint, MaybeScalar)> = Vec::with_capacity(items.len());
    for (k, &(_, i)) in items.iter().enumerate() {
        let Some(index) = group.pubkey_index(session.pubkeys[i]) else {
            return false;
        };
        let weight = if k == 0 {
            MaybeScalar::one()
        } else {
            batch_weight(rng)
        };
        lhs += weight * MaybeScalar::from(session.partial_signatures[i]);
        let nonce = &session.pubnonces[i];
        r1.push((
            MaybePoint::from(nonce.R1).negate_if(ctx.values.nonce_parity),
            weight,
        ));
        r2.push((
            MaybePoint::from(nonce.R2).negate_if(ctx.values.nonce_parity),
            weight,
        ));
        key_weights[index] += weight;
    }
    let keys: Vec<(MaybePoint, MaybeScalar)> = group
        .effective_pubkeys
        .iter()
        .copied()
        .zip(key_weights)
        .filter(|(_, w)| *w != MaybeScalar::Zero)
        .collect();

    let x = MaybePoint::lincomb_vartime_slice(&r1);
    let y = MaybePoint::lincomb_vartime_slice(&r2);
    let z = MaybePoint::lincomb_vartime_slice(&keys);
    let rhs = MaybePoint::lincomb_vartime([
        (x, MaybeScalar::one()),
        (y, ctx.values.b),
        (z.negate_if(ctx.values.challenge_parity), ctx.values.e),
    ]);
    lhs.base_point_mul_vartime() == rhs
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

#[cfg(all(test, feature = "rand"))]
mod tests {
    use super::*;
    use crate::{sign_partial, AggNonce, Keypair, PubNonce, SecNonce, SessionVerificationContext};
    use rand::SeedableRng as _;
    use secp::{Point, Scalar};

    /// The factored single-session form and the merged form draw the same
    /// weights in the same order, so with one seed they check the very same
    /// equation and must agree, on valid and on tampered batches.
    #[test]
    fn factored_and_merged_forms_agree() {
        let mut rng = rand::thread_rng();
        let keypairs: Vec<Keypair> = (0..6)
            .map(|_| Keypair::new(Scalar::random(&mut rng)))
            .collect();
        let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
        let group = KeyAggContext::new(pubkeys.clone()).unwrap();
        let message = b"factored";
        let secnonces: Vec<SecNonce> = keypairs
            .iter()
            .map(|kp| SecNonce::build_with_seckey(&mut rng, *kp).build())
            .collect();
        let pubnonces: Vec<PubNonce> = secnonces.iter().map(|n| n.public_nonce()).collect();
        let aggnonce = AggNonce::sum(pubnonces.iter());
        let psigs: Vec<MaybeScalar> = keypairs
            .iter()
            .zip(secnonces)
            .map(|(kp, n)| sign_partial(&group, *kp, n, &aggnonce, message).unwrap())
            .collect();
        let context =
            SessionVerificationContext::new(&group, &aggnonce, MaybePoint::Infinity, message)
                .unwrap();
        let items: Vec<(usize, usize)> = (0..6).map(|i| (0, i)).collect();

        let mut tampered = psigs.clone();
        tampered[4] = tampered[4] + MaybeScalar::one();
        let mut swapped = psigs.clone();
        swapped.swap(1, 2);
        let mut wrong_key = pubkeys.clone();
        wrong_key[3] = pubkeys[0];
        for (psigs, keys, valid) in [
            (&psigs, &pubkeys, true),
            (&tampered, &pubkeys, false),
            (&swapped, &pubkeys, false),
            (&psigs, &wrong_key, false),
        ] {
            let batch = [SessionBatch {
                context: &context,
                partial_signatures: psigs,
                pubkeys: keys,
                pubnonces: &pubnonces,
            }];
            for seed in 0..4u64 {
                let factored = session_combination_holds(
                    &mut rand::rngs::StdRng::seed_from_u64(seed),
                    &batch[0],
                    &group,
                    &items,
                );
                let merged = merged_combination_holds(
                    &mut rand::rngs::StdRng::seed_from_u64(seed),
                    &batch,
                    &group,
                    &items,
                );
                assert_eq!(factored, merged, "seed {seed}");
                assert_eq!(factored, valid, "seed {seed}");
            }
        }
    }

    /// Factored against merged evaluation of one session's batch, across
    /// committee sizes, to see where (if anywhere) the merged form wins. The
    /// merged form's single MSM crosses the Pippenger threshold at 171
    /// signers (3 * 171 = 513 terms), the factored form's three MSMs only at
    /// 512 signers.
    ///
    /// `cargo test --release -p musig2 --no-default-features --features p521,rand
    ///  --lib factored_vs_merged_timing -- --ignored --nocapture`
    #[test]
    #[ignore]
    fn factored_vs_merged_timing() {
        use std::time::Instant;
        let mut rng = rand::thread_rng();
        println!(
            "{:>8} {:>12} {:>12} {:>8}",
            "signers", "factored ms", "merged ms", "ratio"
        );
        for n in [
            2usize, 5, 10, 20, 32, 50, 100, 128, 170, 171, 200, 256, 511, 512, 1024,
        ] {
            let keypairs: Vec<Keypair> = (0..n)
                .map(|_| Keypair::new(Scalar::random(&mut rng)))
                .collect();
            let pubkeys: Vec<Point> = keypairs.iter().map(|kp| kp.pubkey()).collect();
            let group = KeyAggContext::new(pubkeys.clone()).unwrap();
            let message = b"factored vs merged";
            let secnonces: Vec<SecNonce> = keypairs
                .iter()
                .map(|kp| SecNonce::build_with_seckey(&mut rng, *kp).build())
                .collect();
            let pubnonces: Vec<PubNonce> = secnonces.iter().map(|n| n.public_nonce()).collect();
            let aggnonce = AggNonce::sum(pubnonces.iter());
            let psigs: Vec<MaybeScalar> = keypairs
                .iter()
                .zip(secnonces)
                .map(|(kp, sn)| sign_partial(&group, *kp, sn, &aggnonce, message).unwrap())
                .collect();
            let context =
                SessionVerificationContext::new(&group, &aggnonce, MaybePoint::Infinity, message)
                    .unwrap();
            let batch = [SessionBatch {
                context: &context,
                partial_signatures: &psigs,
                pubkeys: &pubkeys,
                pubnonces: &pubnonces,
            }];
            let items: Vec<(usize, usize)> = (0..n).map(|i| (0, i)).collect();

            let reps = (2000 / n).clamp(3, 200);
            let time = |f: &mut dyn FnMut() -> bool| {
                assert!(f());
                let start = Instant::now();
                for _ in 0..reps {
                    assert!(std::hint::black_box(f()));
                }
                start.elapsed().as_secs_f64() * 1e3 / reps as f64
            };
            let factored = time(&mut || {
                session_combination_holds(&mut rand::thread_rng(), &batch[0], &group, &items)
            });
            let merged = time(&mut || {
                merged_combination_holds(&mut rand::thread_rng(), &batch, &group, &items)
            });
            println!(
                "{n:>8} {factored:>12.2} {merged:>12.2} {:>8.2}",
                factored / merged
            );
        }
    }
}
