//! Variable-time arithmetic for public values.
//!
//! These functions take time that depends on their inputs. Use them only
//! where every input is public, such as signature verification. Never pass a
//! secret key, a secret nonce or anything derived from one.
//!
//! Linear combinations interleave signed digits over affine tables (see
//! `trees.rs`): a short scalar skips the doublings for its leading zero bits,
//! and all terms share one chain of doublings. Exceptional sums fall back to
//! `primeorder`'s wNAF code, and large combinations use Pippenger's method.

mod generator;
mod lincomb;

mod pippenger;
#[cfg(all(test, feature = "rand"))]
mod tests;
mod trees;
#[cfg(test)]
mod trees_tests;

impl MaybePoint {
    /// The sum of public points, in variable time. It adds them as affine points level by level over one common
    /// denominator and inverts once (see `trees.rs`), and falls back to [`MaybePoint::sum`] if a level meets two
    /// points with one x-coordinate. Public inputs only; see the [module documentation](crate::vartime).
    pub fn sum_vartime(points: &[MaybePoint]) -> MaybePoint {
        let finite: Vec<Point> = points.iter().filter_map(|p| p.into_option()).collect();
        match finite.len() {
            0 => MaybePoint::Infinity,
            1 => MaybePoint::Valid(finite[0]),
            _ => {
                let affine: Vec<trees::Affine> = finite.iter().map(trees::affine).collect();
                match trees::tree_sum(&affine).and_then(|a| trees::point(&a)) {
                    Some(p) => MaybePoint::Valid(p),
                    None => MaybePoint::sum(points),
                }
            }
        }
    }

    /// `s·G + k₁·P₁ + ... + kₙ·Pₙ` for public inputs, in variable time. The generator's digits share the chain of
    /// doublings of the other terms and come from a wide table built once, so `s·G` adds little to the combination
    /// (see `trees.rs`). An exceptional sum or a result at infinity is computed by [`MaybeScalar::base_point_mul_vartime`]
    /// and `primeorder`'s wNAF code instead. Public inputs only; see the [module documentation](crate::vartime).
    pub fn lincomb_with_generator_vartime(
        s: MaybeScalar,
        terms: &[(MaybePoint, MaybeScalar)],
    ) -> MaybePoint {
        let live: Vec<(Point, MaybeScalar)> = terms
            .iter()
            .filter_map(|(p, k)| match (p, k) {
                (MaybePoint::Valid(p), MaybeScalar::Valid(_)) => Some((*p, *k)),
                _ => None,
            })
            .collect();
        match trees::lincomb_with_generator(s, &live).and_then(|a| trees::point(&a)) {
            Some(p) => MaybePoint::Valid(p),
            None => s.base_point_mul_vartime() + wnaf(terms),
        }
    }

    /// `s·G + j₁·Q₁ + ... + jₘ·Qₘ + k₁·P₁ + ... + kₙ·Pₙ` for public inputs, in variable time, where each `Qᵢ` comes
    /// as a [`PointTable`]. As with the generator in [`MaybePoint::lincomb_with_generator_vartime`], the scalar of a
    /// point with a table is cut into eight parts of 72 bits and its digits come from the table, so a combination with
    /// no other terms takes 72 doublings even when `s` and the `jᵢ` are full width. An exceptional
    /// sum or a result at infinity is computed by [`MaybeScalar::base_point_mul_vartime`] and `primeorder`'s wNAF code
    /// instead. Public inputs only; see the [module documentation](crate::vartime).
    pub fn lincomb_with_tables_vartime(
        s: MaybeScalar,
        tabled: &[(&PointTable, MaybeScalar)],
        terms: &[(MaybePoint, MaybeScalar)],
    ) -> MaybePoint {
        let live: Vec<(Point, MaybeScalar)> = terms
            .iter()
            .filter_map(|(p, k)| match (p, k) {
                (MaybePoint::Valid(p), MaybeScalar::Valid(_)) => Some((*p, *k)),
                _ => None,
            })
            .collect();
        let wide: Vec<(&trees::WideTables, MaybeScalar)> =
            tabled.iter().map(|(t, k)| (&t.tables, *k)).collect();
        match trees::lincomb_with_tables(s, &wide, &live).and_then(|a| trees::point(&a)) {
            Some(p) => MaybePoint::Valid(p),
            None => {
                let all: Vec<(MaybePoint, MaybeScalar)> = tabled
                    .iter()
                    .map(|(t, k)| (MaybePoint::Valid(t.point), *k))
                    .chain(terms.iter().copied())
                    .collect();
                s.base_point_mul_vartime() + wnaf(&all)
            }
        }
    }

    /// `k·P` for each public pair, in variable time. The pairs share three inversions, and every step is a mixed
    /// addition of an affine table entry (see `trees.rs`). A product that meets an exceptional sum is computed by
    /// `primeorder`'s wNAF code instead. Public inputs only; see the [module documentation](crate::vartime).
    pub fn multiply_each_vartime(terms: &[(MaybePoint, MaybeScalar)]) -> Vec<MaybePoint> {
        let live: Vec<(Point, MaybeScalar)> = terms
            .iter()
            .filter_map(|(p, k)| match (p, k) {
                (MaybePoint::Valid(p), MaybeScalar::Valid(_)) => Some((*p, *k)),
                _ => None,
            })
            .collect();
        let mut products = trees::multiples(&live).into_iter();
        terms
            .iter()
            .map(|(p, k)| match (p, k) {
                (MaybePoint::Valid(_), MaybeScalar::Valid(_)) => {
                    match products.next().flatten().and_then(|a| trees::point(&a)) {
                        Some(q) => MaybePoint::Valid(q),
                        None => wnaf(&[(*p, *k)]),
                    }
                }
                _ => MaybePoint::Infinity,
            })
            .collect()
    }
}

/// A public point with tables of its multiples, for repeated variable-time products with it, such as verifying many
/// signatures under one key with [`MaybePoint::lincomb_with_tables_vartime`]. It holds the odd multiples up to 127 of
/// the point and of `2^72`, `2^144`, ..., `2^504` times the point, in affine form (512 points, about 74 KB), and takes
/// about as long to make as two signature verifications. Public points only; see the [module documentation](crate::vartime).
#[derive(Clone)]
pub struct PointTable {
    point: Point,
    tables: trees::WideTables,
}

impl PointTable {
    /// Makes the tables of a public point.
    pub fn new(point: Point) -> PointTable {
        PointTable {
            point,
            tables: trees::wide_tables(&point).expect("P-521 has prime order"),
        }
    }

    /// The point these tables are of.
    pub fn point(&self) -> Point {
        self.point
    }
}

impl From<Point> for PointTable {
    fn from(point: Point) -> PointTable {
        PointTable::new(point)
    }
}

impl std::fmt::Debug for PointTable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PointTable")
            .field("point", &self.point)
            .finish_non_exhaustive()
    }
}

use pippenger::{pippenger, PIPPENGER_THRESHOLD};

use lincomb::{interleaved, pippenger_window, wnaf};

/// The multi-scalar multiplication methods behind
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

    /// Interleaved signed digits with affine tables and mixed additions, whatever the number of terms.
    pub fn interleaved(terms: &[(MaybePoint, MaybeScalar)]) -> MaybePoint {
        super::interleaved(terms)
    }

    /// Pippenger with the given window.
    pub fn pippenger(terms: &[(MaybePoint, MaybeScalar)], window: usize) -> MaybePoint {
        super::pippenger(terms, window)
    }

    /// Pippenger with the given window and `primeorder`'s complete formulas, without the common-denominator buckets.
    pub fn pippenger_complete(terms: &[(MaybePoint, MaybeScalar)], window: usize) -> MaybePoint {
        super::pippenger::pippenger_complete(terms, window)
    }

    /// The window the dispatcher picks for `n` terms.
    pub fn pippenger_window(n: usize) -> usize {
        super::pippenger_window(n)
    }
}

use crate::{MaybePoint, MaybeScalar, Point};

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
