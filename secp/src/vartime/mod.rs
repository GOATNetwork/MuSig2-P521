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

mod generator;
mod lincomb;
#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
mod pippenger;
#[cfg(all(test, feature = "rand"))]
mod tests;

#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
use pippenger::{pippenger, PIPPENGER_THRESHOLD};
#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
use lincomb::{pippenger_window, wnaf};

/// The two multi-scalar multiplication methods behind
/// [`MaybePoint::lincomb_vartime_slice`], each on its own, for benchmarks
/// and tests. Not a stable API.
#[doc(hidden)]
#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
pub mod msm {
    use crate::{MaybePoint, MaybeScalar};

    /// From this many terms the dispatcher uses Pippenger.
    pub const PIPPENGER_THRESHOLD: usize = super::PIPPENGER_THRESHOLD;

    /// Interleaved wNAF, whatever the number of terms.
    pub fn wnaf(terms: &[(MaybePoint, MaybeScalar)]) -> MaybePoint {
        super::wnaf(terms)
    }

    /// Pippenger with the given window.
    pub fn pippenger(terms: &[(MaybePoint, MaybeScalar)], window: usize) -> MaybePoint {
        super::pippenger(terms, window)
    }

    /// The window the dispatcher picks for `n` terms.
    pub fn pippenger_window(n: usize) -> usize {
        super::pippenger_window(n)
    }
}

#[cfg(all(any(feature = "k256", feature = "p384", feature = "p521"), not(feature = "secp256k1")))]
use crate::MaybePoint;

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
