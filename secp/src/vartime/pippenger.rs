use super::from_projective;
#[cfg(all(any(feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
use crate::k256;
use crate::{MaybePoint, MaybeScalar};

/// From this many terms, [`MaybePoint::lincomb_vartime_slice`] uses Pippenger's
/// method instead of interleaved wNAF.
#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
pub(super) const PIPPENGER_THRESHOLD: usize = 512;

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
