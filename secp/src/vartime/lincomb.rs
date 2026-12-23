use crate::{MaybePoint, MaybeScalar};

use super::{from_projective, pippenger, projective, PIPPENGER_THRESHOLD};

impl MaybePoint {
    /// Computes `k1 * P1 + ... + kN * PN` in variable time, sharing the
    /// doublings across all terms. Public inputs only; see the
    /// [module documentation](crate::vartime).
    pub fn lincomb_vartime<const N: usize>(terms: [(MaybePoint, MaybeScalar); N]) -> MaybePoint {
        interleaved(&terms)
    }
}

impl MaybePoint {
    /// [`MaybePoint::lincomb_vartime`] for a number of terms known only at run
    /// time, such as a batch of signatures. Public inputs only; see the
    /// [module documentation](crate::vartime).
    pub fn lincomb_vartime_slice(terms: &[(MaybePoint, MaybeScalar)]) -> MaybePoint {
        {
            // Measured on P-521: interleaved signed digits win below about
            // 150 terms, full-width or 256-bit; from 160 terms Pippenger with
            // common-denominator buckets is faster. See benches/msm.rs.
            if terms.len() >= PIPPENGER_THRESHOLD {
                return pippenger(terms, pippenger_window(terms.len()));
            }
            interleaved(terms)
        }
    }
}

/// The Pippenger window for `n` terms: `log2(n) - 3`, clamped to `4..=10`.
pub(super) fn pippenger_window(n: usize) -> usize {
    (n.max(1).ilog2() as usize).saturating_sub(3).clamp(4, 10)
}

/// Interleaved signed digits over all terms with affine tables and mixed additions (`trees.rs`), or `primeorder`'s
/// `lincomb_vartime` where that meets an exceptional sum or ends at infinity.
pub(super) fn interleaved(terms: &[(MaybePoint, MaybeScalar)]) -> MaybePoint {
    let live: Vec<(crate::Point, MaybeScalar)> = terms
        .iter()
        .filter_map(|(p, k)| match (p, k) {
            (MaybePoint::Valid(p), MaybeScalar::Valid(_)) => Some((*p, *k)),
            _ => None,
        })
        .collect();
    if live.is_empty() {
        return MaybePoint::Infinity;
    }
    match super::trees::lincomb(&live).and_then(|a| super::trees::point(&a)) {
        Some(p) => MaybePoint::Valid(p),
        None => wnaf(terms),
    }
}

/// Interleaved wNAF over all terms, `primeorder`'s `lincomb_vartime`.
pub(super) fn wnaf(terms: &[(MaybePoint, MaybeScalar)]) -> MaybePoint {
    use p521::elliptic_curve::ops::LinearCombination as _;
    let terms: Vec<(p521::ProjectivePoint, p521::Scalar)> = terms
        .iter()
        .map(|(p, k)| (projective(p), p521::Scalar::from(*k)))
        .collect();
    from_projective(p521::ProjectivePoint::lincomb_vartime(terms.as_slice()))
}
