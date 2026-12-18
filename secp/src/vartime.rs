//! Variable-time arithmetic for public values.
//!
//! These functions take time that depends on their inputs. Use them only
//! where every input is public, such as signature verification. Never pass a
//! secret key, a secret nonce or anything derived from one.
//!
//! On the RustCrypto backends they call `primeorder`'s wNAF code: a lone
//! scalar skips the doublings for its leading zero bits, and a linear
//! combination shares one chain of doublings across all its terms. On
//! secp256k1 (libsecp256k1) they fall back to the constant-time operations.

use crate::{MaybePoint, MaybeScalar};

#[cfg(all(any(feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
use crate::k256;

#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
fn projective(point: &MaybePoint) -> k256::ProjectivePoint {
    match point {
        MaybePoint::Valid(p) => p.inner.to_projective(),
        MaybePoint::Infinity => k256::ProjectivePoint::IDENTITY,
    }
}

#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
fn from_projective(point: k256::ProjectivePoint) -> MaybePoint {
    k256::PublicKey::from_affine(point.to_affine())
        .map(MaybePoint::from)
        .unwrap_or(MaybePoint::Infinity)
}

impl MaybeScalar {
    /// Computes `self * G` in variable time. Public scalars only; see the
    /// [module documentation](crate::vartime).
    ///
    /// With the RustCrypto backends this uses the curve's precomputed
    /// generator table.
    pub fn base_point_mul_vartime(&self) -> MaybePoint {
        #[cfg(feature = "secp256k1")]
        return self.base_point_mul();

        #[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
        return {
            #[allow(unused_imports)]
            use k256::elliptic_curve::ops::MulByGeneratorVartime as _;
            from_projective(k256::ProjectivePoint::mul_by_generator_vartime(
                &k256::Scalar::from(*self),
            ))
        };
    }
}

impl MaybePoint {
    /// Computes `k1 * P1 + ... + kN * PN` in variable time, sharing the
    /// doublings across all terms. Public inputs only; see the
    /// [module documentation](crate::vartime).
    pub fn lincomb_vartime<const N: usize>(terms: [(MaybePoint, MaybeScalar); N]) -> MaybePoint {
        #[cfg(feature = "secp256k1")]
        return terms.into_iter().map(|(p, k)| k * p).sum();

        #[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
        return {
            use k256::elliptic_curve::ops::LinearCombination as _;
            let terms = terms.map(|(p, k)| (projective(&p), k256::Scalar::from(k)));
            from_projective(k256::ProjectivePoint::lincomb_vartime(&terms))
        };
    }
}

impl MaybePoint {
    /// [`MaybePoint::lincomb_vartime`] for a number of terms known only at run
    /// time, such as a batch of signatures. Public inputs only; see the
    /// [module documentation](crate::vartime).
    pub fn lincomb_vartime_slice(terms: &[(MaybePoint, MaybeScalar)]) -> MaybePoint {
        #[cfg(feature = "secp256k1")]
        return terms.iter().map(|&(p, k)| k * p).sum();

        #[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
        return {
            // Measured on P-521: interleaved wNAF and Pippenger tie near 300
            // terms; from 1,000 terms Pippenger is clearly faster.
            if terms.len() >= PIPPENGER_THRESHOLD {
                let window = (terms.len().ilog2() as usize).saturating_sub(3).clamp(4, 10);
                return pippenger(terms, window);
            }
            use k256::elliptic_curve::ops::LinearCombination as _;
            let terms: Vec<(k256::ProjectivePoint, k256::Scalar)> = terms
                .iter()
                .map(|(p, k)| (projective(p), k256::Scalar::from(*k)))
                .collect();
            from_projective(k256::ProjectivePoint::lincomb_vartime(terms.as_slice()))
        };
    }
}

/// From this many terms, [`MaybePoint::lincomb_vartime_slice`] uses Pippenger's
/// method instead of interleaved wNAF.
#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
const PIPPENGER_THRESHOLD: usize = 512;

/// Pippenger's bucket method over signed `window`-bit digits.
///
/// Each scalar is recoded into digits in `[-2^(window-1), 2^(window-1)]`, so
/// a window needs only `2^(window-1)` buckets; a negative digit adds the
/// negated point, which is free for an affine point. Each window costs one
/// mixed addition per term plus about `2^window` additions to fold the
/// buckets, and all windows share one chain of doublings.
#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
pub(crate) fn pippenger(terms: &[(MaybePoint, MaybeScalar)], window: usize) -> MaybePoint {
    #[allow(unused_imports)]
    use k256::elliptic_curve::{group::Group as _, PrimeField as _};

    let bytes = crate::SCALAR_BYTES;
    let bits = 8 * bytes;
    // One extra window holds the final carry of the signed recoding.
    let windows = bits.div_ceil(window) + 1;
    let half = 1i32 << (window - 1);

    let mut points: Vec<k256::AffinePoint> = Vec::with_capacity(terms.len());
    let mut digits: Vec<i32> = Vec::with_capacity(terms.len() * windows);
    for (point, scalar) in terms {
        let MaybePoint::Valid(point) = point else { continue };
        if *scalar == MaybeScalar::Zero {
            continue;
        }
        points.push(*point.inner.as_affine());
        let repr = k256::Scalar::from(*scalar).to_repr();
        let mut carry = 0i32;
        for w in 0..windows {
            let mut raw = 0i32;
            for bit in (w * window..((w + 1) * window).min(bits)).rev() {
                let byte = repr[bytes - 1 - bit / 8];
                raw = (raw << 1) | ((byte >> (bit % 8)) & 1) as i32;
            }
            let mut d = raw + carry;
            carry = 0;
            if d > half {
                d -= 1 << window;
                carry = 1;
            }
            digits.push(d);
        }
    }

    let mut buckets = vec![k256::ProjectivePoint::IDENTITY; half as usize];
    let mut result = k256::ProjectivePoint::IDENTITY;
    for w in (0..windows).rev() {
        for _ in 0..window {
            result = result.double();
        }
        buckets.fill(k256::ProjectivePoint::IDENTITY);
        for (t, point) in points.iter().enumerate() {
            let d = digits[t * windows + w];
            if d > 0 {
                buckets[(d - 1) as usize] += point;
            } else if d < 0 {
                buckets[(-d - 1) as usize] += -*point;
            }
        }
        // Σ d·B_d as a running sum from the top bucket down.
        let mut running = k256::ProjectivePoint::IDENTITY;
        let mut sum = k256::ProjectivePoint::IDENTITY;
        for bucket in buckets.iter().rev() {
            running += bucket;
            sum += running;
        }
        result += sum;
    }
    from_projective(result)
}

#[cfg(all(test, feature = "rand"))]
mod tests {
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
        assert_eq!(MaybeScalar::Zero.base_point_mul_vartime(), MaybePoint::Infinity);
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
            .map(|i| (terms[i % terms.len()].0, MaybeScalar::from(Scalar::random(&mut rng))))
            .collect();
        let expected_big: MaybePoint = big.iter().map(|&(p, k)| k * p).sum();
        assert_eq!(MaybePoint::lincomb_vartime_slice(&big), expected_big);
        #[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
        for window in 2..=9 {
            assert_eq!(super::pippenger(&terms, window), expected, "window {window}");
            let mut with_gaps = terms.clone();
            with_gaps[3].0 = MaybePoint::Infinity;
            with_gaps[5].1 = MaybeScalar::Zero;
            let expected: MaybePoint = with_gaps.iter().map(|&(p, k)| k * p).sum();
            assert_eq!(super::pippenger(&with_gaps, window), expected, "window {window}");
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

    /// Timing for choosing the Pippenger window and crossover:
    /// `cargo test --release -p secp --no-default-features --features p521,rand
    ///  --lib msm_timing -- --ignored --nocapture`
    #[test]
    #[ignore]
    #[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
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
            let wnaf = time(&|| MaybePoint::lincomb_vartime_slice(&terms));
            let mut line = format!("n={n:5} wnaf={wnaf:8.2}ms");
            for window in 3..=10 {
                let t = time(&|| super::pippenger(&terms, window));
                line += &format!(" c{window}={t:7.2}");
            }
            println!("{line}");
        }
    }
}
