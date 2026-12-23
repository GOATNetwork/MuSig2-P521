use super::from_projective;

use crate::{MaybePoint, MaybeScalar};

/// From this many terms, [`MaybePoint::lincomb_vartime_slice`] uses Pippenger's
/// method instead of interleaved signed digits.
pub(super) const PIPPENGER_THRESHOLD: usize = 160;

/// Pippenger's bucket method over signed `window`-bit digits, with the buckets of each window summed over one
/// common denominator (`trees.rs`), or [`pippenger_complete`] where that meets an exceptional sum or ends at infinity.
pub(crate) fn pippenger(terms: &[(MaybePoint, MaybeScalar)], window: usize) -> MaybePoint {
    let Some((points, digits, windows)) = recode(terms, window) else {
        return MaybePoint::Infinity;
    };
    let affine: Vec<super::trees::Affine> = points.iter().map(super::trees::affine).collect();
    match super::trees::pippenger(&affine, &digits, windows, window)
        .and_then(|a| super::trees::point(&a))
    {
        Some(p) => MaybePoint::Valid(p),
        None => pippenger_complete(terms, window),
    }
}

/// Pippenger's bucket method over signed `window`-bit digits, with `primeorder`'s complete formulas.
///
/// Each scalar is recoded into digits in `[-2^(window-1), 2^(window-1)]`, so
/// a window needs only `2^(window-1)` buckets; a negative digit adds the
/// negated point, which is free for an affine point. Each window costs one
/// mixed addition per term plus about `2^window` additions to fold the
/// buckets, and all windows share one chain of doublings. Only the bits up
/// to the widest scalar's length are recoded.
pub(crate) fn pippenger_complete(terms: &[(MaybePoint, MaybeScalar)], window: usize) -> MaybePoint {
    #[allow(unused_imports)]
    use p521::elliptic_curve::group::Group as _;

    let Some((points, digits, windows)) = recode(terms, window) else {
        return MaybePoint::Infinity;
    };
    let points: Vec<p521::AffinePoint> = points.iter().map(|p| *p.inner.as_affine()).collect();
    let half = 1i32 << (window - 1);

    let mut buckets = vec![p521::ProjectivePoint::IDENTITY; half as usize];
    let mut result = p521::ProjectivePoint::IDENTITY;
    for w in (0..windows).rev() {
        for _ in 0..window {
            result = result.double();
        }
        buckets.fill(p521::ProjectivePoint::IDENTITY);
        for (t, point) in points.iter().enumerate() {
            let d = digits[t * windows + w];
            if d > 0 {
                buckets[(d - 1) as usize] += point;
            } else if d < 0 {
                buckets[(-d - 1) as usize] += -*point;
            }
        }
        // Σ d·B_d as a running sum from the top bucket down.
        let mut running = p521::ProjectivePoint::IDENTITY;
        let mut sum = p521::ProjectivePoint::IDENTITY;
        for bucket in buckets.iter().rev() {
            running += bucket;
            sum += running;
        }
        result += sum;
    }
    from_projective(result)
}

/// The finite points with a nonzero scalar, and their signed digits in `[-2^(window-1), 2^(window-1)]`, as
/// `digits[t * windows + w]`, with the number of windows; `None` if no term is left.
fn recode(
    terms: &[(MaybePoint, MaybeScalar)],
    window: usize,
) -> Option<(Vec<crate::Point>, Vec<i32>, usize)> {
    #[allow(unused_imports)]
    use p521::elliptic_curve::PrimeField as _;

    let bytes = crate::SCALAR_BYTES;

    let mut points: Vec<crate::Point> = Vec::with_capacity(terms.len());
    let mut reprs: Vec<p521::FieldBytes> = Vec::with_capacity(terms.len());
    for (point, scalar) in terms {
        let MaybePoint::Valid(point) = point else {
            continue;
        };
        if *scalar == MaybeScalar::Zero {
            continue;
        }
        points.push(*point);
        reprs.push(p521::Scalar::from(*scalar).to_repr());
    }

    // Recode only as many bits as the widest scalar has, so that a batch of
    // short scalars (256-bit weights or challenges on P-521) skips the empty
    // top windows: their doublings, bucket resets and folds.
    let bits = reprs
        .iter()
        .map(|repr| significant_bits(repr))
        .max()
        .unwrap_or(0);
    if bits == 0 {
        return None;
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
    Some((points, digits, windows))
}

/// The bit length of a big-endian scalar encoding.
pub(super) fn significant_bits(repr: &[u8]) -> usize {
    match repr.iter().position(|&b| b != 0) {
        Some(i) => 8 * (repr.len() - i) - repr[i].leading_zeros() as usize,
        None => 0,
    }
}
