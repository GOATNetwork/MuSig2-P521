use crate::{MaybePoint, MaybeScalar};

use super::from_projective;

impl MaybeScalar {
    /// Computes `self * G` in variable time. Public scalars only; see the
    /// [module documentation](crate::vartime).
    ///
    /// With the RustCrypto backends this uses the curve's precomputed
    /// generator table.
    pub fn base_point_mul_vartime(&self) -> MaybePoint {
        return {
            #[allow(unused_imports)]
            use p521::elliptic_curve::ops::MulByGeneratorVartime as _;
            from_projective(p521::ProjectivePoint::mul_by_generator_vartime(
                &p521::Scalar::from(*self),
            ))
        };
    }
}
