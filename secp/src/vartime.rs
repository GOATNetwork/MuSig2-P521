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
            use k256::elliptic_curve::ops::LinearCombination as _;
            let terms: Vec<(k256::ProjectivePoint, k256::Scalar)> = terms
                .iter()
                .map(|(p, k)| (projective(p), k256::Scalar::from(*k)))
                .collect();
            from_projective(k256::ProjectivePoint::lincomb_vartime(terms.as_slice()))
        };
    }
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
}
