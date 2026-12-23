//! Multi-scalar multiplication on public inputs: `primeorder`'s wNAF,
//! interleaved signed digits with affine tables, and Pippenger, and the
//! dispatcher `lincomb_vartime_slice`, which switches from the second to the
//! third at `PIPPENGER_THRESHOLD` (160) terms. `pippenger_complete` is
//! Pippenger with `primeorder`'s complete formulas, the method before the
//! buckets were summed over a common denominator.
//!
//! Sizes bracket the threshold (159, 160, 161) and the batch shapes the
//! musig2 verifiers produce: `2k + N` terms for `k` partial signatures over
//! `N` signers. Scalars are full width, or 256 bits wide like the batch
//! weights and libp521 Draft 5's short challenge.
//!
//! Run with:
//!   cargo bench -p secp --no-default-features --features p521,rand --bench msm
//!
//! RustCrypto backends only; on secp256k1 (libsecp256k1) the variable-time
//! functions fall back to constant-time arithmetic.

mod rustcrypto {
    use std::time::Duration;

    use criterion::{criterion_group, BenchmarkId, Criterion, Throughput};
    use secp::vartime::msm;
    use secp::{MaybePoint, MaybeScalar, Scalar, G};

    const SIZES: [usize; 11] = [64, 128, 159, 160, 161, 256, 512, 768, 1024, 2048, 4096];

    fn terms(n: usize, short: bool) -> Vec<(MaybePoint, MaybeScalar)> {
        let mut rng = rand::thread_rng();
        (0..n)
            .map(|_| {
                let point = MaybePoint::from(Scalar::random(&mut rng) * G);
                let scalar = if short {
                    let mut bytes = [0u8; secp::SCALAR_BYTES];
                    rand::RngCore::fill_bytes(&mut rng, &mut bytes[secp::SCALAR_BYTES - 32..]);
                    MaybeScalar::reduce_from(&bytes)
                } else {
                    MaybeScalar::from(Scalar::random(&mut rng))
                };
                (point, scalar)
            })
            .collect()
    }

    fn bench_msm(c: &mut Criterion) {
        for short in [false, true] {
            let name = if short {
                "msm_256bit_scalars"
            } else {
                "msm_full_scalars"
            };
            let mut group = c.benchmark_group(name);
            group.sample_size(10);
            group.warm_up_time(Duration::from_secs(1));
            group.measurement_time(Duration::from_secs(3));
            let all = terms(*SIZES.last().unwrap(), short);
            for n in SIZES {
                let t = &all[..n];
                group.throughput(Throughput::Elements(n as u64));
                group.bench_with_input(BenchmarkId::new("wnaf", n), t, |b, t| {
                    b.iter(|| msm::wnaf(t))
                });
                group.bench_with_input(BenchmarkId::new("interleaved", n), t, |b, t| {
                    b.iter(|| msm::interleaved(t))
                });
                group.bench_with_input(BenchmarkId::new("pippenger", n), t, |b, t| {
                    b.iter(|| msm::pippenger(t, msm::pippenger_window(n)))
                });
                group.bench_with_input(BenchmarkId::new("pippenger_complete", n), t, |b, t| {
                    b.iter(|| msm::pippenger_complete(t, msm::pippenger_window(n)))
                });
                group.bench_with_input(BenchmarkId::new("dispatch", n), t, |b, t| {
                    b.iter(|| MaybePoint::lincomb_vartime_slice(t))
                });
            }
            group.finish();
        }
    }

    criterion_group!(benches, bench_msm);
}

fn main() {
    rustcrypto::benches();
    criterion::Criterion::default()
        .configure_from_args()
        .final_summary();
}
