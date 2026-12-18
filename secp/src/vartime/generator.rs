use crate::{MaybePoint, MaybeScalar};

#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
use super::from_projective;
#[cfg(all(any(feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
use crate::k256;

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
