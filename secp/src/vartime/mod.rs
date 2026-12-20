//! Variable-time arithmetic for public values.
//!
//! These functions take time that depends on their inputs. Use them only
//! where every input is public, such as signature verification. Never pass a
//! secret key, a secret nonce or anything derived from one.
//!
//! The P-521 backend calls `primeorder`'s wNAF code: a lone
//! scalar skips the doublings for its leading zero bits, and a linear
//! combination shares one chain of doublings across all its terms.

mod generator;
mod lincomb;

mod pippenger;
#[cfg(all(test, feature = "rand"))]
mod tests;

use pippenger::{pippenger, PIPPENGER_THRESHOLD};

use lincomb::{pippenger_window, wnaf};

/// The two multi-scalar multiplication methods behind
/// [`MaybePoint::lincomb_vartime_slice`], each on its own, for benchmarks
/// and tests. Not a stable API.
#[doc(hidden)]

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

use crate::MaybePoint;

fn projective(point: &MaybePoint) -> p521::ProjectivePoint {
    match point {
        MaybePoint::Valid(p) => p.inner.to_projective(),
        MaybePoint::Infinity => p521::ProjectivePoint::IDENTITY,
    }
}

fn from_projective(point: p521::ProjectivePoint) -> MaybePoint {
    p521::PublicKey::from_affine(point.to_affine())
        .map(MaybePoint::from)
        .unwrap_or(MaybePoint::Infinity)
}
