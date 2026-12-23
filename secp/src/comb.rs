//! `k·G` in constant time by a signed comb, after Anthropic's crypto-notes, note 000002 ("Fast P-384 and P-521",
//! chapters 5 and 6), with RustCrypto's field arithmetic.
//!
//! Of `k` and `n - k`, one is below `2^520`; its lowest bit is set, and `G` is subtracted at the end if that bit was
//! clear. The odd result `K` is written with 520 signs, `K = Σ eᵢ·2^i` for `eᵢ = ±1`, whose bits are those of
//! `(K - 1)/2 + 2^519`. A comb of eight tables, five teeth and thirteen columns covers the 520 bit positions. Every
//! operand of every addition and doubling is then a sum over its own bit positions, all of whose weights add up to
//! less than `n`, so no operand is at infinity and no two are equal or opposite (the odd-digit lemma of chapter 6):
//! the incomplete Jacobian formulas hold for every scalar, without a branch or a masked correction. The table entries
//! are read by scanning all of them, and the code takes no branch and no memory address from the scalar.

use p521::elliptic_curve::group::{Curve as _, Group as _};
use p521::elliptic_curve::hazmat::FieldArithmetic;
use p521::elliptic_curve::sec1::ToSec1Point as _;
use p521::elliptic_curve::PrimeField as _;
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};

use crate::{Point, Scalar};

type Fe = <p521::NistP521 as FieldArithmetic>::FieldElement;

/// Tables of the comb.
const TABLES: usize = 8;
/// Bit positions each table entry covers, `COLUMNS` apart.
const TEETH: usize = 5;
/// Shifts of the teeth, each one doubling.
const COLUMNS: usize = 13;
/// Entries of a table: the sign patterns whose top tooth is positive.
const ENTRIES: usize = 1 << (TEETH - 1);
/// Bit positions of the recoding.
const POSITIONS: usize = 520;

const _: () = assert!(TABLES * TEETH * COLUMNS == POSITIONS);

#[derive(Clone, Copy)]
struct Affine {
    x: Fe,
    y: Fe,
}

#[derive(Clone, Copy)]
struct Jacobian {
    x: Fe,
    y: Fe,
    z: Fe,
}

impl ConditionallySelectable for Jacobian {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Jacobian {
            x: Fe::conditional_select(&a.x, &b.x, choice),
            y: Fe::conditional_select(&a.y, &b.y, choice),
            z: Fe::conditional_select(&a.z, &b.z, choice),
        }
    }
}

/// The tables of the comb and `G`, in affine form.
struct Tables {
    tables: Vec<[Affine; ENTRIES]>,
    g: Affine,
}

/// Table `m`, entry `i`: `2^(m·TEETH·COLUMNS)` times `2^((TEETH-1)·COLUMNS) + Σ ±2^(j·COLUMNS)` over the lower teeth
/// `j`, the sign of tooth `j` being `+` where bit `j` of `i` is set, times `G`, in affine form.
static TABLE: once_cell::sync::Lazy<Tables> = once_cell::sync::Lazy::new(|| {
    let mut bases = Vec::with_capacity(TABLES * TEETH);
    let mut p = p521::ProjectivePoint::GENERATOR;
    for position in 0..POSITIONS {
        if position % COLUMNS == 0 {
            bases.push(p);
        }
        p = p.double();
    }
    let mut points = Vec::with_capacity(TABLES * ENTRIES);
    for m in 0..TABLES {
        let teeth = &bases[m * TEETH..(m + 1) * TEETH];
        for i in 0..ENTRIES {
            let mut sum = teeth[TEETH - 1];
            for (j, tooth) in teeth[..TEETH - 1].iter().enumerate() {
                sum = if (i >> j) & 1 == 1 {
                    sum + tooth
                } else {
                    sum - tooth
                };
            }
            points.push(sum);
        }
    }
    points.push(p521::ProjectivePoint::GENERATOR);
    let mut affine = vec![p521::AffinePoint::IDENTITY; points.len()];
    p521::ProjectivePoint::batch_normalize(&points, &mut affine);
    let coordinates = |a: &p521::AffinePoint| {
        let encoded = a.to_sec1_point(false);
        let bytes = encoded.as_bytes();
        let field = |b: &[u8]| {
            Fe::from_repr(p521::FieldBytes::try_from(b).expect("66 bytes")).expect("canonical")
        };
        Affine {
            x: field(&bytes[1..67]),
            y: field(&bytes[67..133]),
        }
    };
    let g = coordinates(&affine.pop().expect("G"));
    Tables {
        tables: affine
            .as_chunks::<ENTRIES>()
            .0
            .iter()
            .map(|chunk| chunk.each_ref().map(coordinates))
            .collect(),
        g,
    }
});

/// `2P` for P-521's `a = -3` (dbl-2001-b), for any finite `P`, since P-521 has no point of order two.
fn double(p: &Jacobian) -> Jacobian {
    let delta = p.z.square();
    let gamma = p.y.square();
    let beta = p.x.multiply(&gamma);
    let t = p.x.sub(&delta).multiply(&p.x.add(&delta));
    let alpha = t.double().add(&t);
    let beta4 = beta.double().double();
    let x = alpha.square().sub(&beta4.double());
    let z = p.y.add(&p.z).square().sub(&gamma).sub(&delta);
    let gamma2 = gamma.square().double();
    let y = alpha
        .multiply(&beta4.sub(&x))
        .sub(&gamma2.double().double());
    Jacobian { x, y, z }
}

/// `P + Q` for a finite affine `Q` (madd-2007-bl), correct when `P` is finite and `P ≠ ±Q`.
fn add_affine(p: &Jacobian, q: &Affine) -> Jacobian {
    let z1z1 = p.z.square();
    let u2 = q.x.multiply(&z1z1);
    let s2 = q.y.multiply(&p.z).multiply(&z1z1);
    let h = u2.sub(&p.x);
    let hh = h.square();
    let i = hh.double().double();
    let j = h.multiply(&i);
    let r = s2.sub(&p.y).double();
    let v = p.x.multiply(&i);
    let x = r.square().sub(&j).sub(&v.double());
    let y = r.multiply(&v.sub(&x)).sub(&p.y.multiply(&j).double());
    let z = p.z.add(&h).square().sub(&z1z1).sub(&hh);
    Jacobian { x, y, z }
}

/// The entry of `table` for the teeth `signs` (bit `j` set for a `+` at tooth `j`), read by scanning the whole table.
fn lookup(table: &[Affine; ENTRIES], signs: u32) -> Affine {
    let negative = !Choice::from(((signs >> (TEETH - 1)) & 1) as u8);
    let low = signs & (ENTRIES as u32 - 1);
    let index = u32::conditional_select(&low, &(low ^ (ENTRIES as u32 - 1)), negative);
    let mut out = table[0];
    for (i, entry) in table.iter().enumerate().skip(1) {
        let hit = (i as u32).ct_eq(&index);
        out.x.conditional_assign(&entry.x, hit);
        out.y.conditional_assign(&entry.y, hit);
    }
    out.y = Fe::conditional_select(&out.y, &out.y.neg(), negative);
    out
}

/// `k·G` in constant time.
pub(crate) fn base_mul(k: &Scalar) -> Point {
    let high = Choice::from(k.serialize()[0] & 1);
    let mut bytes = k.negate_if(high).serialize();
    let even = Choice::from(!bytes[bytes.len() - 1] & 1);
    bytes[bytes.len() - 1] |= 1;
    let bit = |position: usize| -> u32 {
        if position == POSITIONS - 1 {
            1
        } else {
            let p = position + 1;
            ((bytes[bytes.len() - 1 - p / 8] >> (p % 8)) & 1) as u32
        }
    };
    let Tables { tables: table, g } = &*TABLE;
    let mut acc: Option<Jacobian> = None;
    for column in (0..COLUMNS).rev() {
        if let Some(a) = acc.as_mut() {
            *a = double(a);
        }
        for (m, entries) in table.iter().enumerate() {
            let mut signs = 0;
            for tooth in 0..TEETH {
                signs |= bit(m * TEETH * COLUMNS + tooth * COLUMNS + column) << tooth;
            }
            let e = lookup(entries, signs);
            acc = Some(match &acc {
                None => Jacobian {
                    x: e.x,
                    y: e.y,
                    z: Fe::ONE,
                },
                Some(a) => add_affine(a, &e),
            });
        }
    }
    let acc = acc.expect("the comb has columns");
    let less = add_affine(
        &acc,
        &Affine {
            x: g.x,
            y: g.y.neg(),
        },
    );
    let mut r = Jacobian::conditional_select(&acc, &less, even);
    r.y = Fe::conditional_select(&r.y, &r.y.neg(), high);
    let zi = Option::<Fe>::from(r.z.invert()).expect("no step meets infinity");
    let zi2 = zi.square();
    let mut out = [4u8; 133];
    out[1..67].copy_from_slice(&r.x.multiply(&zi2).to_repr());
    out[67..].copy_from_slice(&r.y.multiply(&zi2.multiply(&zi)).to_repr());
    Point::try_from(&out[..]).expect("on the curve")
}
