//! Statistical timing tests for P-521 (ADVERSARIAL.md, item 7).
//!
//! The method is dudect's (Reparaz, Balasch and Verbauwhede, "Dude, is my
//! code constant time?", DATE 2017). Each target runs on inputs from two
//! classes, a fixed input and uniformly random ones, interleaved at random.
//! Each call is timed with the CPU's cycle counter, and Welch's t-test
//! compares the two timing distributions. The timings are also cropped at
//! several upper percentiles, because a leak can hide in the tail and noise
//! can drown it there; the largest |t| over the crops is reported.
//!
//! |t| above 4.5 means the two classes take measurably different time: a
//! leak. Below it means none was found at this sample size, which is not a
//! proof of absence. A control with a deliberate early exit must cross the
//! threshold, or the harness lacks the power to see anything.
//!
//! These tests are slow and need a quiet core, so they are ignored by
//! default. Run them in release mode, pinned to one core:
//!
//! ```text
//! taskset -c 3 cargo test --release --no-default-features --features p521,rand \
//!     --lib ct_tests -- --ignored --nocapture --test-threads=1
//! ```
//!
//! `PQMUSIG2_CT_SCALE` multiplies every sample count (default 1).

use rand::{Rng as _, RngCore as _, SeedableRng as _};
use std::hint::black_box;

const THRESHOLD: f64 = 4.5;

/// Upper percentiles the timings are cropped at; 100 keeps all of them.
const CROPS: [f64; 6] = [100.0, 99.9, 99.0, 95.0, 90.0, 80.0];

#[cfg(target_arch = "x86_64")]
fn cycles() -> u64 {
    use std::arch::x86_64::{_mm_lfence, _rdtsc};
    // lfence keeps the timed call from being reordered across the reads.
    unsafe {
        _mm_lfence();
        let t = _rdtsc();
        _mm_lfence();
        t
    }
}

#[cfg(not(target_arch = "x86_64"))]
fn cycles() -> u64 {
    use std::sync::OnceLock;
    use std::time::Instant;
    static START: OnceLock<Instant> = OnceLock::new();
    START.get_or_init(Instant::now).elapsed().as_nanos() as u64
}

/// Welch's t statistic for two samples.
fn welch_t(a: &[f64], b: &[f64]) -> f64 {
    let stats = |xs: &[f64]| {
        let n = xs.len() as f64;
        let mean = xs.iter().sum::<f64>() / n;
        let var = xs.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / (n - 1.0);
        (n, mean, var)
    };
    let (na, ma, va) = stats(a);
    let (nb, mb, vb) = stats(b);
    (ma - mb) / (va / na + vb / nb).sqrt()
}

fn samples(base: usize) -> usize {
    let scale: usize = std::env::var("PQMUSIG2_CT_SCALE")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);
    base * scale
}

/// Times `op` on fixed-class and random-class inputs and returns the
/// largest |t| over the crops.
fn max_t<I>(
    name: &str,
    n: usize,
    fixed: impl Fn() -> I,
    mut random: impl FnMut(&mut rand::rngs::StdRng) -> I,
    op: impl Fn(&I),
) -> f64 {
    let mut rng = rand::rngs::StdRng::seed_from_u64(0x7031_7521);
    let classes: Vec<bool> = (0..n).map(|_| rng.gen()).collect();
    let inputs: Vec<I> = classes
        .iter()
        .map(|&is_random| if is_random { random(&mut rng) } else { fixed() })
        .collect();

    for input in inputs.iter().take(n / 10 + 1) {
        op(black_box(input));
    }

    let times: Vec<u64> = inputs
        .iter()
        .map(|input| {
            let start = cycles();
            op(black_box(input));
            cycles().wrapping_sub(start)
        })
        .collect();

    let mut sorted = times.clone();
    sorted.sort_unstable();
    let mut worst: f64 = 0.0;
    let mut report = Vec::new();
    for crop in CROPS {
        let idx = ((crop / 100.0) * (n as f64 - 1.0)).round() as usize;
        let limit = sorted[idx.min(n - 1)];
        let (mut f, mut r) = (Vec::new(), Vec::new());
        for (&t, &is_random) in times.iter().zip(&classes) {
            if t <= limit {
                if is_random { r.push(t as f64) } else { f.push(t as f64) }
            }
        }
        let t = welch_t(&f, &r);
        report.push(format!("p{crop}: {t:+.2}"));
        worst = worst.max(t.abs());
    }
    println!(
        "{name}: n = {n}, median {} cycles, max |t| = {worst:.2}  [{}]",
        sorted[n / 2],
        report.join(", ")
    );
    worst
}

fn random_bytes(rng: &mut rand::rngs::StdRng) -> [u8; 66] {
    let mut b = [0u8; 66];
    rng.fill_bytes(&mut b);
    b
}

fn random_scalar(rng: &mut rand::rngs::StdRng) -> secp::Scalar {
    secp::Scalar::reduce_from(&random_bytes(rng))
}

/// Not constant-time on purpose: an early-exit comparison. If this does not
/// cross the threshold, the harness cannot see a leak of this size and the
/// other results mean nothing.
#[test]
#[ignore]
fn control_early_exit_compare_leaks() {
    fn naive_eq(a: &[u8; 66], b: &[u8; 66]) -> bool {
        for i in 0..66 {
            if a[i] != b[i] {
                return false;
            }
        }
        true
    }
    let target = [0xFFu8; 66];
    let t = max_t(
        "control: early-exit compare",
        samples(200_000),
        || [0xFFu8; 66],
        random_bytes,
        |x| {
            black_box(naive_eq(black_box(x), &target));
        },
    );
    assert!(t > THRESHOLD, "the harness did not detect a known leak (|t| = {t:.2})");
}

/// libp521's `H`: 66 hash bytes reduced mod n over all 528 bits. It reduces
/// every nonce hash, whose input holds the secret key.
#[test]
#[ignore]
fn libp521_hash_reduction() {
    let t = max_t(
        "ciphersuite reduce (libp521 H)",
        samples(200_000),
        || [0xFFu8; 66],
        random_bytes,
        |x| {
            black_box(super::suite::reduce(x));
        },
    );
    assert!(t < THRESHOLD, "timing depends on the input (|t| = {t:.2})");
}

/// `secp::Scalar::reduce_from`, crypto-bigint's `rem` (defect 9).
#[test]
#[ignore]
fn secp_scalar_reduce_from() {
    let t = max_t(
        "secp Scalar::reduce_from",
        samples(200_000),
        || [0xFFu8; 66],
        random_bytes,
        |x| {
            black_box(secp::Scalar::reduce_from(x));
        },
    );
    assert!(t < THRESHOLD, "timing depends on the input (|t| = {t:.2})");
}

/// `secp::MaybeScalar::reduce_from`, elliptic-curve's `Reduce`.
#[test]
#[ignore]
fn secp_maybe_scalar_reduce_from() {
    let t = max_t(
        "secp MaybeScalar::reduce_from",
        samples(200_000),
        || [0xFFu8; 66],
        random_bytes,
        |x| {
            black_box(secp::MaybeScalar::reduce_from(x));
        },
    );
    assert!(t < THRESHOLD, "timing depends on the input (|t| = {t:.2})");
}

/// libp521 NonceGen: hashing the secret key and reducing twice. The secret
/// key is the class; the seed and message are fixed. `build_with_seckey`
/// also derives the public key, so `dG` is in the timed region too.
#[test]
#[ignore]
fn libp521_nonce_generation() {
    let seed = [0x5Au8; crate::widths::NONCE_SEED];
    let t = max_t(
        "SecNonce build (libp521 NonceGen)",
        samples(100_000),
        secp::Scalar::one,
        random_scalar,
        |sk| {
            let nonce = crate::SecNonce::build_with_seckey(seed, *sk)
                .with_message(b"timing")
                .build();
            black_box(&nonce);
        },
    );
    assert!(t < THRESHOLD, "timing depends on the secret key (|t| = {t:.2})");
}

/// Solo Schnorr signing, end to end: nonce derivation, `kG`, challenge and
/// `s = k + e*d`. The secret key is the class. The key pair is built outside
/// the timed region, so `dG` is not measured.
#[test]
#[ignore]
fn libp521_sign_solo() {
    let t = max_t(
        "sign_solo",
        samples(20_000),
        || crate::Keypair::new(secp::Scalar::one()),
        |rng| crate::Keypair::new(random_scalar(rng)),
        |keypair| {
            let sig: crate::LiftedSignature =
                crate::sign_solo(keypair.clone(), b"timing", [0x5Au8; crate::widths::NONCE_SEED]);
            black_box(sig);
        },
    );
    assert!(t < THRESHOLD, "timing depends on the secret key (|t| = {t:.2})");
}
