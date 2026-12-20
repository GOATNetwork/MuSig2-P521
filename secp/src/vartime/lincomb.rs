use crate::{MaybePoint, MaybeScalar};

use super::{from_projective, pippenger, projective, PIPPENGER_THRESHOLD};

impl MaybePoint {
    /// Computes `k1 * P1 + ... + kN * PN` in variable time, sharing the
    /// doublings across all terms. Public inputs only; see the
    /// [module documentation](crate::vartime).
    pub fn lincomb_vartime<const N: usize>(terms: [(MaybePoint, MaybeScalar); N]) -> MaybePoint {
        return {
            use p521::elliptic_curve::ops::LinearCombination as _;
            let terms = terms.map(|(p, k)| (projective(&p), p521::Scalar::from(k)));
            from_projective(p521::ProjectivePoint::lincomb_vartime(&terms))
        };
    }
}

impl MaybePoint {
    /// [`MaybePoint::lincomb_vartime`] for a number of terms known only at run
    /// time, such as a batch of signatures. Public inputs only; see the
    /// [module documentation](crate::vartime).
    pub fn lincomb_vartime_slice(terms: &[(MaybePoint, MaybeScalar)]) -> MaybePoint {
        return {
            // Measured on P-521: interleaved wNAF and Pippenger tie near 300
            // terms; from 1,000 terms Pippenger is clearly faster. See
            // benches/msm.rs.
            if terms.len() >= PIPPENGER_THRESHOLD {
                return pippenger(terms, pippenger_window(terms.len()));
            }
            wnaf(terms)
        };
    }
}

/// The Pippenger window for `n` terms: `log2(n) - 3`, clamped to `4..=10`.

pub(super) fn pippenger_window(n: usize) -> usize {
    (n.max(1).ilog2() as usize).saturating_sub(3).clamp(4, 10)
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
