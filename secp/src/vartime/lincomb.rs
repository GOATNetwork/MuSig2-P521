use crate::{MaybePoint, MaybeScalar};

#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
use super::{from_projective, pippenger, projective, PIPPENGER_THRESHOLD};
#[cfg(all(any(feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
use crate::k256;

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
