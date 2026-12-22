use crate::{MaybePoint, MaybeScalar, Scalar, G};

#[test]
fn vartime_matches_constant_time() {
    let mut rng = rand::thread_rng();
    for _ in 0..16 {
        let k = MaybeScalar::from(Scalar::random(&mut rng));
        assert_eq!(k.base_point_mul_vartime(), k * G);

        let p = MaybePoint::from(Scalar::random(&mut rng) * G);
        let q = MaybePoint::from(Scalar::random(&mut rng) * G);
        let a = MaybeScalar::from(Scalar::random(&mut rng));
        let b = MaybeScalar::from(Scalar::random(&mut rng));
        assert_eq!(
            MaybePoint::lincomb_vartime([(p, a), (q, b), (p, MaybeScalar::one())]),
            a * p + b * q + p
        );
        // Short scalars, the shape of a 256-bit challenge.
        let mut bytes = [0u8; crate::SCALAR_BYTES];
        bytes[crate::SCALAR_BYTES - 32..].fill(0x5a);
        let short = MaybeScalar::from(Scalar::reduce_from(&bytes));
        assert_eq!(MaybePoint::lincomb_vartime([(p, short)]), short * p);
    }
    assert_eq!(
        MaybeScalar::Zero.base_point_mul_vartime(),
        MaybePoint::Infinity
    );
    let terms: Vec<(MaybePoint, MaybeScalar)> = (0..9)
        .map(|_| {
            (
                MaybePoint::from(Scalar::random(&mut rng) * G),
                MaybeScalar::from(Scalar::random(&mut rng)),
            )
        })
        .collect();
    let expected: MaybePoint = terms.iter().map(|&(p, k)| k * p).sum();
    assert_eq!(MaybePoint::lincomb_vartime_slice(&terms), expected);
    assert_eq!(MaybePoint::lincomb_vartime_slice(&[]), MaybePoint::Infinity);
    // Above the Pippenger threshold.
    let big: Vec<(MaybePoint, MaybeScalar)> = (0..600)
        .map(|i| {
            (
                terms[i % terms.len()].0,
                MaybeScalar::from(Scalar::random(&mut rng)),
            )
        })
        .collect();
    let expected_big: MaybePoint = big.iter().map(|&(p, k)| k * p).sum();
    assert_eq!(MaybePoint::lincomb_vartime_slice(&big), expected_big);

    for window in 2..=9 {
        assert_eq!(
            super::pippenger(&terms, window),
            expected,
            "window {window}"
        );
        let mut with_gaps = terms.clone();
        with_gaps[3].0 = MaybePoint::Infinity;
        with_gaps[5].1 = MaybeScalar::Zero;
        let expected: MaybePoint = with_gaps.iter().map(|&(p, k)| k * p).sum();
        assert_eq!(
            super::pippenger(&with_gaps, window),
            expected,
            "window {window}"
        );
    }
    let p = MaybePoint::from(Scalar::one() * G);
    assert_eq!(
        MaybePoint::lincomb_vartime([(p, MaybeScalar::one()), (-p, MaybeScalar::one())]),
        MaybePoint::Infinity
    );
    assert_eq!(
        MaybePoint::lincomb_vartime([(MaybePoint::Infinity, MaybeScalar::one())]),
        MaybePoint::Infinity
    );
}

/// Quick timing for choosing the Pippenger window and crossover (the
/// Criterion version is benches/msm.rs):
/// `cargo test --release -p secp --no-default-features --features p521,rand
///  --lib msm_timing -- --ignored --nocapture`
#[test]
#[ignore]
fn msm_timing() {
    use std::time::Instant;
    let mut rng = rand::thread_rng();
    for n in [16usize, 32, 64, 128, 300, 1000, 2100] {
        let terms: Vec<(MaybePoint, MaybeScalar)> = (0..n)
            .map(|_| {
                (
                    MaybePoint::from(Scalar::random(&mut rng) * G),
                    MaybeScalar::from(Scalar::random(&mut rng)),
                )
            })
            .collect();
        let reps = (4000 / n).max(2);
        let time = |f: &dyn Fn() -> MaybePoint| {
            let start = Instant::now();
            for _ in 0..reps {
                std::hint::black_box(f());
            }
            start.elapsed().as_secs_f64() * 1e3 / reps as f64
        };
        let wnaf = time(&|| super::wnaf(&terms));
        let mut line = format!("n={n:5} wnaf={wnaf:8.2}ms");
        for window in 3..=10 {
            let t = time(&|| super::pippenger(&terms, window));
            line += &format!(" c{window}={t:7.2}");
        }
        println!("{line}");
    }
}

/// Both sides of the Pippenger threshold, and both methods at each size,
/// agree with the constant-time sum, for full-width and 256-bit scalars.
#[test]

fn dispatch_boundary_matches_constant_time() {
    let mut rng = rand::thread_rng();
    let t = super::PIPPENGER_THRESHOLD;
    assert_eq!(t, 512);
    // Points with known discrete logs, built by addition, so the expected
    // value is one scalar multiplication: sum(k_i * d_i * G) = (sum k_i d_i) G.
    let q = Scalar::random(&mut rng);
    let mut logs: Vec<MaybeScalar> = Vec::with_capacity(t + 1);
    let mut points: Vec<MaybePoint> = Vec::with_capacity(t + 1);
    let mut d = MaybeScalar::from(Scalar::random(&mut rng));
    let qg = MaybePoint::from(q * G);
    let mut p = d * G;
    for _ in 0..=t {
        logs.push(d);
        points.push(p);
        d += MaybeScalar::from(q);
        p += qg;
    }
    for short in [false, true] {
        let scalars: Vec<MaybeScalar> = (0..t + 1)
            .map(|_| {
                if short {
                    let mut bytes = [0u8; crate::SCALAR_BYTES];
                    rand::RngCore::fill_bytes(&mut rng, &mut bytes[crate::SCALAR_BYTES - 32..]);
                    MaybeScalar::reduce_from(&bytes)
                } else {
                    MaybeScalar::from(Scalar::random(&mut rng))
                }
            })
            .collect();
        for n in [t - 1, t, t + 1] {
            let terms: Vec<(MaybePoint, MaybeScalar)> = points[..n]
                .iter()
                .copied()
                .zip(scalars[..n].iter().copied())
                .collect();
            let log: MaybeScalar = logs[..n]
                .iter()
                .zip(&scalars[..n])
                .map(|(&d, &k)| d * k)
                .sum();
            let expected = log * G;
            assert_eq!(
                MaybePoint::lincomb_vartime_slice(&terms),
                expected,
                "dispatch n={n} short={short}"
            );
            assert_eq!(super::wnaf(&terms), expected, "wnaf n={n} short={short}");
            assert_eq!(
                super::pippenger(&terms, super::pippenger_window(n)),
                expected,
                "pippenger n={n} short={short}"
            );
        }
    }
    for (n, w) in [
        (1, 4),
        (128, 4),
        (511, 5),
        (512, 6),
        (1024, 7),
        (4096, 9),
        (1 << 20, 10),
    ] {
        assert_eq!(super::pippenger_window(n), w, "window for {n}");
    }
}

/// Pippenger sizes its windows from the widest scalar present. Mixed widths,
/// tiny scalars, widths that end exactly on a window boundary (whose top
/// digit carries into the extra window) and all-zero input must all match
/// the expected sum, for every window.
#[test]

fn pippenger_with_short_and_mixed_scalars() {
    let mut rng = rand::thread_rng();
    let q = Scalar::random(&mut rng);
    let qg = MaybePoint::from(q * G);
    let mut d = MaybeScalar::from(Scalar::random(&mut rng));
    let mut p = d * G;
    let mut logs = Vec::new();
    let mut points = Vec::new();
    for _ in 0..40 {
        logs.push(d);
        points.push(p);
        d += MaybeScalar::from(q);
        p += qg;
    }
    let scalar_of_width = |bits: usize, rng: &mut rand::rngs::ThreadRng| -> MaybeScalar {
        let mut bytes = [0u8; crate::SCALAR_BYTES];
        let full = bits / 8;
        rand::RngCore::fill_bytes(rng, &mut bytes[crate::SCALAR_BYTES - full..]);
        if !bits.is_multiple_of(8) {
            bytes[crate::SCALAR_BYTES - full - 1] = rand::Rng::gen::<u8>(rng) >> (8 - bits % 8);
        }
        // Force the top bit, so the width is exact.
        let top = bits - 1;
        bytes[crate::SCALAR_BYTES - 1 - top / 8] |= 1 << (top % 8);
        MaybeScalar::reduce_from(&bytes)
    };
    let cases: Vec<Vec<usize>> = vec![
        vec![256; 40],
        vec![1; 40],
        (0..40).map(|i| if i % 3 == 0 { 256 } else { 64 }).collect(),
        (0..40)
            .map(|i| [5, 6, 7, 8, 12, 24, 30, 36, 60, 64][i % 10])
            .collect(),
        (0..40)
            .map(|i| {
                if i == 7 {
                    8 * crate::SCALAR_BYTES - 7
                } else {
                    128
                }
            })
            .collect(),
    ];
    for widths in &cases {
        let scalars: Vec<MaybeScalar> = widths
            .iter()
            .map(|&b| scalar_of_width(b.min(crate::SCALAR_BYTES * 8 - 8), &mut rng))
            .collect();
        let terms: Vec<(MaybePoint, MaybeScalar)> = points
            .iter()
            .copied()
            .zip(scalars.iter().copied())
            .collect();
        let log: MaybeScalar = logs.iter().zip(&scalars).map(|(&d, &k)| d * k).sum();
        let expected = log * G;
        for window in 2..=10 {
            assert_eq!(
                super::pippenger(&terms, window),
                expected,
                "window {window} widths {:?}",
                &widths[..4]
            );
        }
    }
    let zeros: Vec<(MaybePoint, MaybeScalar)> =
        points.iter().map(|&p| (p, MaybeScalar::Zero)).collect();
    assert_eq!(super::pippenger(&zeros, 5), MaybePoint::Infinity);
    assert_eq!(super::pippenger(&[], 5), MaybePoint::Infinity);
}

#[test]

fn significant_bits_of_encodings() {
    assert_eq!(super::pippenger::significant_bits(&[0, 0, 0]), 0);
    assert_eq!(super::pippenger::significant_bits(&[0, 0, 1]), 1);
    assert_eq!(super::pippenger::significant_bits(&[0, 0x80, 0]), 16);
    assert_eq!(super::pippenger::significant_bits(&[1, 0, 0]), 17);
}
