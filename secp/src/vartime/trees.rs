//! Sums and multiples of public points by the methods of Anthropic's crypto-notes, note 000002 ("Fast P-384 and
//! P-521", chapter 3): affine points added level by level over one common denominator, with the symmetric form of the
//! chord formula, and tables and results normalized with one inversion shared by all of them. Field arithmetic is
//! RustCrypto's. Every input is public, and the code branches on it.

use p521::elliptic_curve::hazmat::FieldArithmetic;
use p521::elliptic_curve::sec1::ToSec1Point as _;
use p521::elliptic_curve::PrimeField as _;

use crate::{MaybeScalar, Point};

pub(crate) type Fe = <p521::NistP521 as FieldArithmetic>::FieldElement;

/// A point as `(x, y)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Affine {
    pub(crate) x: Fe,
    pub(crate) y: Fe,
}

/// `(X : Y : Z)` for the affine point `(X/Z², Y/Z³)`.
#[derive(Clone, Copy, Debug)]
struct Jacobian {
    x: Fe,
    y: Fe,
    z: Fe,
}

pub(crate) fn affine(point: &Point) -> Affine {
    let encoded = point.inner.as_affine().to_sec1_point(false);
    let bytes = encoded.as_bytes();
    let field = |b: &[u8]| {
        Fe::from_repr(p521::FieldBytes::try_from(b).expect("66 bytes")).expect("canonical")
    };
    Affine {
        x: field(&bytes[1..67]),
        y: field(&bytes[67..133]),
    }
}

pub(crate) fn point(a: &Affine) -> Option<Point> {
    let mut bytes = [4u8; 133];
    bytes[1..67].copy_from_slice(&a.x.to_repr());
    bytes[67..].copy_from_slice(&a.y.to_repr());
    Point::try_from(&bytes[..]).ok()
}

/// The sum of the points, or `None` if a level met two points with one x-coordinate (a sum that is a doubling or
/// infinity), which the caller then adds another way. See [`forest_sum`].
pub(crate) fn tree_sum(points: &[Affine]) -> Option<Affine> {
    forest_sum(vec![points.iter().map(|p| (p.x, p.y)).collect()])?.pop()?
}

/// The sum of each list of points, all lists at once: `None` for an empty list, and `None` overall if a level met two
/// points with one x-coordinate (a sum that is a doubling or infinity), which the caller then adds another way.
///
/// Each level pairs the points of every list, all at one scale, and puts every pair of every list over the product
/// `Q` of the differences of their x-coordinates. The cofactor of a pair, `Q` over its own difference, comes from
/// prefix and suffix products, and the sums come out at a common scale again, so the next level needs no inversion;
/// the last point of a list of odd length, or a list already summed, is only rescaled. A sum takes five
/// multiplications in the symmetric form: from the midpoint of the chord, `2y` of its third point is
/// `r + λ(2x₃ − s)`. Levels alternate between returning `2y` and taking `2y` back to `y`, so nothing is halved on the
/// way, and each level returns the negated sums. One inversion at the end gives every result in affine form.
pub(crate) fn forest_sum(mut lists: Vec<Vec<(Fe, Fe)>>) -> Option<Vec<Option<Affine>>> {
    let (mut doubled, mut negated, mut scale) = (false, false, Fe::ONE);
    let mut prefix = Vec::new();
    while lists.iter().any(|l| l.len() > 1) {
        prefix.clear();
        prefix.push(Fe::ONE);
        for list in &lists {
            for [(x1, _), (x2, _)] in list.as_chunks::<2>().0 {
                let last = prefix[prefix.len() - 1];
                prefix.push(last.multiply(&x2.sub(x1)));
            }
        }
        let mut k = prefix.len() - 1;
        let q = prefix[k];
        if bool::from(q.is_zero()) {
            return None;
        }
        let (q2, q3) = {
            let q2 = q.square();
            (q2, q2.multiply(&q))
        };
        let (w, c) = if doubled {
            (q2.double(), q3.double())
        } else {
            (q2, q3)
        };
        let mut suffix = Fe::ONE;
        for list in lists.iter_mut().rev() {
            let m = list.len() / 2;
            let mut next = vec![(Fe::ZERO, Fe::ZERO); m + list.len() % 2];
            if list.len() % 2 == 1 {
                let (x, y) = list[list.len() - 1];
                let x = if doubled {
                    x.multiply(&w).double()
                } else {
                    x.multiply(&w)
                };
                next[m] = (x, y.multiply(&c).double().neg());
            }
            for i in (0..m).rev() {
                k -= 1;
                let ((x1, y1), (x2, y2)) = (list[2 * i], list[2 * i + 1]);
                let cofactor = prefix[k].multiply(&suffix);
                suffix = suffix.multiply(&x2.sub(&x1));
                let slope = y2.sub(&y1).multiply(&cofactor);
                let ws = w.multiply(&x1.add(&x2));
                let r = y1.add(&y2);
                next[i] = if doubled {
                    let x = slope.square().sub(&ws.double());
                    (x, slope.multiply(&x.sub(&ws)).add(&c.multiply(&r)))
                } else {
                    let x = slope.square().sub(&ws);
                    (x, slope.multiply(&x.double().sub(&ws)).add(&c.multiply(&r)))
                };
            }
            *list = next;
        }
        scale = scale.multiply(&if doubled { q.double() } else { q });
        doubled = !doubled;
        negated = !negated;
    }
    let (inverse, last) = if doubled {
        let halved = Option::<Fe>::from(scale.double().invert_vartime())?;
        (halved.double(), halved)
    } else {
        let inverse = Option::<Fe>::from(scale.invert_vartime())?;
        (inverse, inverse)
    };
    let inverse2 = inverse.square();
    let inverse3 = inverse2.multiply(&last);
    Some(
        lists
            .into_iter()
            .map(|list| {
                list.first().map(|&(x, y)| {
                    let y = y.multiply(&inverse3);
                    Affine {
                        x: x.multiply(&inverse2),
                        y: if negated { y.neg() } else { y },
                    }
                })
            })
            .collect(),
    )
}

/// Affine forms of Jacobian points, with one inversion for all of them (Montgomery's simultaneous inversion), or
/// `None` if a point is at infinity.
fn normalize(points: &[Jacobian]) -> Option<Vec<Affine>> {
    let mut prefix = Vec::with_capacity(points.len() + 1);
    prefix.push(Fe::ONE);
    for p in points {
        let last = prefix[prefix.len() - 1];
        prefix.push(last.multiply(&p.z));
    }
    let mut inverse = Option::<Fe>::from(prefix[points.len()].invert_vartime())?;
    let mut out = vec![
        Affine {
            x: Fe::ZERO,
            y: Fe::ZERO
        };
        points.len()
    ];
    for i in (0..points.len()).rev() {
        let zi = inverse.multiply(&prefix[i]);
        inverse = inverse.multiply(&points[i].z);
        let zi2 = zi.square();
        out[i] = Affine {
            x: points[i].x.multiply(&zi2),
            y: points[i].y.multiply(&zi2.multiply(&zi)),
        };
    }
    Some(out)
}

/// `2P`, for P-521's `a = -3` (dbl-2001-b): 3M + 5S.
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

/// `P + Q` for a finite affine `Q` (madd-2007-bl): 7M + 4S. `None` if the two have one x-coordinate.
fn add_affine(p: &Jacobian, q: &Affine) -> Option<Jacobian> {
    let z1z1 = p.z.square();
    let u2 = q.x.multiply(&z1z1);
    let s2 = q.y.multiply(&p.z).multiply(&z1z1);
    let h = u2.sub(&p.x);
    if bool::from(h.is_zero()) {
        return None;
    }
    let hh = h.square();
    let i = hh.double().double();
    let j = h.multiply(&i);
    let r = s2.sub(&p.y).double();
    let v = p.x.multiply(&i);
    let x = r.square().sub(&j).sub(&v.double());
    let y = r.multiply(&v.sub(&x)).sub(&p.y.multiply(&j).double());
    let z = p.z.add(&h).square().sub(&z1z1).sub(&hh);
    Some(Jacobian { x, y, z })
}

/// The width of the signed digits of [`multiples`]: odd digits up to 15, eight table entries per point.
const WIDTH: u32 = 5;

/// Signed odd digits of a 66-byte big-endian scalar, least significant first, each zero or odd with absolute value
/// below `2^(WIDTH-1)`.
fn digits(bytes: &[u8; 66]) -> Vec<i8> {
    digits_of_width(bytes, WIDTH)
}

/// [`digits`] of the given width, at most 8.
fn digits_of_width(bytes: &[u8; 66], width: u32) -> Vec<i8> {
    let mut limbs = [0u64; 9];
    for (i, b) in bytes.iter().rev().enumerate() {
        limbs[i / 8] |= (*b as u64) << (8 * (i % 8));
    }
    let mut out = Vec::with_capacity(530);
    let window = 1i64 << width;
    while limbs.iter().any(|&l| l != 0) {
        let mut d = 0i64;
        if limbs[0] & 1 == 1 {
            d = (limbs[0] as i64) & (window - 1);
            if d >= window / 2 {
                d -= window;
            }
            if d > 0 {
                let mut borrow = d as u64;
                for l in limbs.iter_mut() {
                    let (v, b) = l.overflowing_sub(borrow);
                    *l = v;
                    borrow = b as u64;
                    if borrow == 0 {
                        break;
                    }
                }
            } else {
                let mut carry = (-d) as u64;
                for l in limbs.iter_mut() {
                    let (v, c) = l.overflowing_add(carry);
                    *l = v;
                    carry = c as u64;
                    if carry == 0 {
                        break;
                    }
                }
            }
        }
        out.push(d as i8);
        for i in 0..9 {
            limbs[i] = (limbs[i] >> 1) | if i < 8 { limbs[i + 1] << 63 } else { 0 };
        }
    }
    out
}

/// `P + Q` for Jacobian points (add-2007-bl): 11M + 5S. `None` if the two have one x-coordinate.
fn add(p: &Jacobian, q: &Jacobian) -> Option<Jacobian> {
    let z1z1 = p.z.square();
    let z2z2 = q.z.square();
    let u1 = p.x.multiply(&z2z2);
    let u2 = q.x.multiply(&z1z1);
    let s1 = p.y.multiply(&q.z).multiply(&z2z2);
    let s2 = q.y.multiply(&p.z).multiply(&z1z1);
    let h = u2.sub(&u1);
    if bool::from(h.is_zero()) {
        return None;
    }
    let i = h.double().square();
    let j = h.multiply(&i);
    let r = s2.sub(&s1).double();
    let v = u1.multiply(&i);
    let x = r.square().sub(&j).sub(&v.double());
    let y = r.multiply(&v.sub(&x)).sub(&s1.multiply(&j).double());
    let z = p.z.add(&q.z).square().sub(&z1z1).sub(&z2z2).multiply(&h);
    Some(Jacobian { x, y, z })
}

/// Table entries per point: the odd multiples `P, 3P, ..., 15P`.
const ENTRIES: usize = 1 << (WIDTH - 2);

/// The odd multiples of every point, all brought to affine form with one inversion, so that every step of a signed-digit
/// loop can be a mixed addition. `None` if one could not be made, which needs a point of order below 16.
fn tables(points: &[Point]) -> Option<Vec<Affine>> {
    let mut out = Vec::with_capacity(points.len() * ENTRIES);
    for p in points {
        let a = affine(p);
        let base = Jacobian {
            x: a.x,
            y: a.y,
            z: Fe::ONE,
        };
        let twice = double(&base);
        out.push(base);
        for _ in 1..ENTRIES {
            let previous = out[out.len() - 1];
            out.push(add(&previous, &twice)?);
        }
    }
    normalize(&out)
}

/// The entry for the odd digit `d` of a table, negated for a negative digit.
fn entry(table: &[Affine], d: i8) -> Affine {
    let e = table[(d.unsigned_abs() as usize) / 2];
    if d < 0 {
        Affine {
            x: e.x,
            y: e.y.neg(),
        }
    } else {
        e
    }
}

/// Adds `e` to the accumulator, starting it if empty. `false` on an exceptional sum.
fn accumulate(acc: &mut Option<Jacobian>, e: &Affine) -> bool {
    *acc = match acc {
        None => Some(Jacobian {
            x: e.x,
            y: e.y,
            z: Fe::ONE,
        }),
        Some(a) => match add_affine(a, e) {
            Some(sum) => Some(sum),
            None => return false,
        },
    };
    true
}

/// `k·P` for each pair, as affine points: `None` where the product is at infinity or where an exceptional sum was
/// met, which the caller computes another way. The tables of all points share one inversion, and the results another.
pub(crate) fn multiples(terms: &[(Point, MaybeScalar)]) -> Vec<Option<Affine>> {
    let points: Vec<Point> = terms.iter().map(|(p, _)| *p).collect();
    let Some(tables) = tables(&points) else {
        return vec![None; terms.len()];
    };
    let mut results: Vec<Option<Jacobian>> = Vec::with_capacity(terms.len());
    for (t, (_, k)) in terms.iter().enumerate() {
        let table = &tables[t * ENTRIES..(t + 1) * ENTRIES];
        let mut acc: Option<Jacobian> = None;
        let mut failed = false;
        for &d in digits(&k.serialize()).iter().rev() {
            if let Some(a) = acc.as_mut() {
                *a = double(a);
            }
            if d != 0 && !accumulate(&mut acc, &entry(table, d)) {
                failed = true;
                break;
            }
        }
        results.push(if failed { None } else { acc });
    }
    let finite: Vec<Jacobian> = results.iter().flatten().copied().collect();
    let Some(mut affine) = normalize(&finite).map(|v| v.into_iter()) else {
        return vec![None; terms.len()];
    };
    results
        .into_iter()
        .map(|r| r.and_then(|_| affine.next()))
        .collect()
}

/// `k₁·P₁ + ... + kₙ·Pₙ` with one chain of doublings for all terms, interleaving their signed digits; the tables share
/// one inversion and the result takes another. `None` at infinity or on an exceptional sum, which the caller then
/// computes another way.
pub(crate) fn lincomb(terms: &[(Point, MaybeScalar)]) -> Option<Affine> {
    lincomb_with_generator(MaybeScalar::Zero, terms)
}

/// The width of the signed digits of a point with wide tables: odd digits up to 127, from 64 entries.
const WIDE_WIDTH: u32 = 8;

/// The scalar of a point with wide tables is cut into parts of this many bytes, each with a table of its own, so that
/// its digits never lengthen a chain beyond `8 · SPLIT_BYTES` doublings.
pub(crate) const SPLIT_BYTES: usize = 9;

/// The number of parts of a scalar of 66 bytes.
const SPLITS: usize = 66usize.div_ceil(SPLIT_BYTES);

/// `P, 3P, ..., 127P` and the same multiples of `2^(8·SPLIT_BYTES·i)·P` for every part `i`, in affine form.
pub(crate) type WideTables = Vec<Vec<Affine>>;

/// The wide tables of the generator, built once.
static GENERATOR_TABLES: once_cell::sync::Lazy<WideTables> =
    once_cell::sync::Lazy::new(|| wide_tables(&Point::generator()).expect("P-521 has prime order"));

/// The wide tables of a point, all entries brought to affine form with one inversion. `None` only for a point of small
/// order, which P-521 does not have.
pub(crate) fn wide_tables(p: &Point) -> Option<WideTables> {
    let a = affine(p);
    let mut start = Jacobian {
        x: a.x,
        y: a.y,
        z: Fe::ONE,
    };
    let entries = 1 << (WIDE_WIDTH - 2);
    let mut all = Vec::with_capacity(SPLITS * entries);
    for part in 0..SPLITS {
        if part > 0 {
            for _ in 0..8 * SPLIT_BYTES {
                start = double(&start);
            }
        }
        let twice = double(&start);
        all.push(start);
        for _ in 1..entries {
            let previous = all[all.len() - 1];
            all.push(add(&previous, &twice)?);
        }
    }
    let all = normalize(&all)?;
    Some(all.chunks(entries).map(<[Affine]>::to_vec).collect())
}

/// The digits of each part of a scalar, least significant part first, for wide tables.
fn split_digits(k: MaybeScalar) -> Vec<Vec<i8>> {
    match k {
        MaybeScalar::Zero => Vec::new(),
        MaybeScalar::Valid(_) => {
            let bytes = k.serialize();
            (0..SPLITS)
                .map(|part| {
                    let end = 66 - part * SPLIT_BYTES;
                    let start = end.saturating_sub(SPLIT_BYTES);
                    let mut piece = [0u8; 66];
                    piece[66 - (end - start)..].copy_from_slice(&bytes[start..end]);
                    digits_of_width(&piece, WIDE_WIDTH)
                })
                .collect()
        }
    }
}

/// `s·G + k₁·P₁ + ... + kₙ·Pₙ` as [`lincomb`], with the generator's digits on the same chain of doublings, taken from
/// wider tables built once, so that `s·G` costs about one mixed addition per nine bits of `s` and no doublings. The
/// tables hold multiples of `G` and of `2^(72i)·G`, and `s` is cut into eight parts of 72 bits, so the generator never
/// takes the chain past 72 doublings: a combination whose other scalars are 256 bits wide stays at 256.
pub(crate) fn lincomb_with_generator(
    s: MaybeScalar,
    terms: &[(Point, MaybeScalar)],
) -> Option<Affine> {
    lincomb_with_tables(s, &[], terms)
}

/// `s·G + j₁·Q₁ + ... + jₘ·Qₘ + k₁·P₁ + ... + kₙ·Pₙ` as [`lincomb_with_generator`], where each `Qᵢ` comes with wide
/// tables of its own, made once by [`wide_tables`]. Its scalar is cut into parts as the generator's is, so terms with
/// wide tables never take the chain past 72 doublings either.
pub(crate) fn lincomb_with_tables(
    s: MaybeScalar,
    tabled: &[(&WideTables, MaybeScalar)],
    terms: &[(Point, MaybeScalar)],
) -> Option<Affine> {
    let points: Vec<Point> = terms.iter().map(|(p, _)| *p).collect();
    let tables = tables(&points)?;
    let digits: Vec<Vec<i8>> = terms.iter().map(|(_, k)| digits(&k.serialize())).collect();
    let wide: Vec<(&WideTables, Vec<Vec<i8>>)> = std::iter::once((&*GENERATOR_TABLES, s))
        .chain(tabled.iter().copied())
        .map(|(t, k)| (t, split_digits(k)))
        .collect();
    let length = digits
        .iter()
        .chain(wide.iter().flat_map(|(_, ds)| ds))
        .map(Vec::len)
        .max()?;
    let mut acc: Option<Jacobian> = None;
    for i in (0..length).rev() {
        if let Some(a) = acc.as_mut() {
            *a = double(a);
        }
        for (parts, digits) in &wide {
            for (ds, table) in digits.iter().zip(parts.iter()) {
                let d = ds.get(i).copied().unwrap_or(0);
                if d != 0 && !accumulate(&mut acc, &entry(table, d)) {
                    return None;
                }
            }
        }
        for (t, ds) in digits.iter().enumerate() {
            let d = ds.get(i).copied().unwrap_or(0);
            if d != 0 && !accumulate(&mut acc, &entry(&tables[t * ENTRIES..(t + 1) * ENTRIES], d)) {
                return None;
            }
        }
    }
    normalize(&[acc?]).map(|v| v[0])
}

/// Pippenger's bucket method over signed digits, `digits[t * windows + w]` being the digit of term `t` in window `w`,
/// each in `[-2^(window-1), 2^(window-1)]`. The buckets of a window are summed together by [`forest_sum`], with one
/// inversion for the window, and folded with mixed additions of the affine bucket sums. `None` on an exceptional sum
/// or a result at infinity, which the caller then computes another way.
pub(crate) fn pippenger(
    points: &[Affine],
    digits: &[i32],
    windows: usize,
    window: usize,
) -> Option<Affine> {
    let half = 1usize << (window - 1);
    let mut result: Option<Jacobian> = None;
    for w in (0..windows).rev() {
        if let Some(r) = result.as_mut() {
            for _ in 0..window {
                *r = double(r);
            }
        }
        let mut lists = vec![Vec::new(); half];
        for (t, p) in points.iter().enumerate() {
            let d = digits[t * windows + w];
            if d > 0 {
                lists[(d - 1) as usize].push((p.x, p.y));
            } else if d < 0 {
                lists[(-d - 1) as usize].push((p.x, p.y.neg()));
            }
        }
        let buckets = forest_sum(lists)?;
        let (mut running, mut sum): (Option<Jacobian>, Option<Jacobian>) = (None, None);
        for bucket in buckets.iter().rev() {
            if let Some(b) = bucket {
                if !accumulate(&mut running, b) {
                    return None;
                }
            }
            if let Some(r) = &running {
                sum = Some(match &sum {
                    None => *r,
                    Some(s) => add(s, r)?,
                });
            }
        }
        if let Some(s) = sum {
            result = Some(match &result {
                None => s,
                Some(r) => add(r, &s)?,
            });
        }
    }
    normalize(&[result?]).map(|v| v[0])
}
