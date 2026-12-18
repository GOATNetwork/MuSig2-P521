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
/// buckets, and all windows share one chain of doublings. Only the bits up
/// to the widest scalar's length are recoded.
#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
pub(crate) fn pippenger(terms: &[(MaybePoint, MaybeScalar)], window: usize) -> MaybePoint {
    #[allow(unused_imports)]
    use k256::elliptic_curve::{group::Group as _, PrimeField as _};

    let bytes = crate::SCALAR_BYTES;

    let mut points: Vec<k256::AffinePoint> = Vec::with_capacity(terms.len());
    let mut reprs: Vec<k256::FieldBytes> = Vec::with_capacity(terms.len());
    for (point, scalar) in terms {
        let MaybePoint::Valid(point) = point else { continue };
        if *scalar == MaybeScalar::Zero {
            continue;
        }
        points.push(*point.inner.as_affine());
        reprs.push(k256::Scalar::from(*scalar).to_repr());
    }

    // Recode only as many bits as the widest scalar has, so that a batch of
    // short scalars (256-bit weights or challenges on P-521) skips the empty
    // top windows: their doublings, bucket resets and folds.
    let bits = reprs.iter().map(|repr| significant_bits(repr)).max().unwrap_or(0);
    if bits == 0 {
        return MaybePoint::Infinity;
    }
    // One extra window holds the final carry of the signed recoding.
    let windows = bits.div_ceil(window) + 1;
    let half = 1i32 << (window - 1);

    let mut digits: Vec<i32> = Vec::with_capacity(points.len() * windows);
    for repr in &reprs {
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

/// The bit length of a big-endian scalar encoding.
#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
pub(super) fn significant_bits(repr: &[u8]) -> usize {
    match repr.iter().position(|&b| b != 0) {
        Some(i) => 8 * (repr.len() - i) - repr[i].leading_zeros() as usize,
        None => 0,
    }
}
