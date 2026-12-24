//! The tree sums and the batched multiples against RustCrypto's complete formulas.

use crate::{MaybePoint, MaybeScalar, Point, Scalar};

fn scalar(i: u64) -> Scalar {
    let mut b = [0u8; 66];
    for (j, x) in b.iter_mut().enumerate() {
        *x = (i
            .wrapping_add(11)
            .wrapping_mul(j as u64 + 97)
            .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            >> 31) as u8;
    }
    b[0] &= 1;
    crate::backend::scalar_from_be(&b).unwrap()
}

fn points(n: usize, seed: u64) -> Vec<MaybePoint> {
    (0..n)
        .map(|i| MaybePoint::Valid(scalar(seed * 1000 + i as u64).base_point_mul()))
        .collect()
}

#[test]
fn tree_sums_match_complete_addition() {
    for n in (0..=40).chain([63, 64, 65, 100, 257]) {
        let ps = points(n, n as u64);
        assert_eq!(
            MaybePoint::sum_vartime(&ps),
            MaybePoint::sum(&ps),
            "{n} points"
        );
    }
}

#[test]
fn exceptional_sums_fall_back() {
    let p = scalar(5).base_point_mul();
    let q = scalar(6).base_point_mul();
    let cases: Vec<Vec<MaybePoint>> = vec![
        vec![p.into(), p.into()],
        vec![p.into(), (-p).into()],
        vec![p.into(), q.into(), p.into(), q.into()],
        vec![p.into(), (-p).into(), q.into()],
        vec![
            p.into(),
            MaybePoint::Infinity,
            q.into(),
            MaybePoint::Infinity,
        ],
        vec![MaybePoint::Infinity, MaybePoint::Infinity],
        vec![p.into(), q.into(), -(p + q)],
    ];
    for c in cases {
        assert_eq!(MaybePoint::sum_vartime(&c), MaybePoint::sum(&c), "{c:?}");
    }
}

#[test]
fn batched_multiples_match_wnaf() {
    let n = MaybeScalar::Valid(Scalar::max());
    let mut short = [0u8; 66];
    short[34..].copy_from_slice(&scalar(77).serialize()[34..]);
    let mut fifteen = [0u8; 66];
    fifteen[65] = 15;
    let specials = [
        MaybeScalar::one(),
        MaybeScalar::two(),
        n,
        n - MaybeScalar::one(),
        MaybeScalar::Valid(crate::backend::scalar_from_be(&short).unwrap()),
        MaybeScalar::Valid(crate::backend::scalar_from_be(&fifteen).unwrap()),
        MaybeScalar::Zero,
    ];
    for count in [1usize, 2, 3, 7, 33] {
        let ps = points(count, 7 + count as u64);
        let mut terms: Vec<(MaybePoint, MaybeScalar)> = ps
            .iter()
            .enumerate()
            .map(|(i, p)| (*p, MaybeScalar::Valid(scalar(500 + i as u64))))
            .collect();
        for (i, k) in specials.iter().enumerate() {
            terms.push((ps[i % count], *k));
        }
        terms.push((MaybePoint::Infinity, MaybeScalar::one()));
        let got = MaybePoint::multiply_each_vartime(&terms);
        for ((p, k), g) in terms.iter().zip(&got) {
            assert_eq!(*g, crate::vartime::msm::wnaf(&[(*p, *k)]), "{k:?}");
        }
    }
}

#[test]
fn a_product_equal_to_a_table_entry_falls_back() {
    let p = scalar(9).base_point_mul();
    for k in [3u8, 5, 15, 16, 17, 31, 32, 33] {
        let mut b = [0u8; 66];
        b[65] = k;
        let k = MaybeScalar::Valid(crate::backend::scalar_from_be(&b).unwrap());
        let got = MaybePoint::multiply_each_vartime(&[(MaybePoint::Valid(p), k)]);
        assert_eq!(
            got[0],
            crate::vartime::msm::wnaf(&[(MaybePoint::Valid(p), k)]),
            "{k:?}"
        );
    }
    let _: Point = p;
}

#[test]
fn interleaved_lincomb_matches_wnaf() {
    let mut short = [0u8; 66];
    short[34..].copy_from_slice(&scalar(91).serialize()[34..]);
    let short = MaybeScalar::Valid(crate::backend::scalar_from_be(&short).unwrap());
    for count in [1usize, 2, 3, 5, 10, 33, 100] {
        let ps = points(count, 40 + count as u64);
        let mut terms: Vec<(MaybePoint, MaybeScalar)> = ps
            .iter()
            .enumerate()
            .map(|(i, p)| (*p, MaybeScalar::Valid(scalar(900 + i as u64))))
            .collect();
        assert_eq!(
            crate::vartime::msm::interleaved(&terms),
            crate::vartime::msm::wnaf(&terms),
            "{count} terms"
        );
        terms[0].1 = short;
        terms.push((MaybePoint::Infinity, MaybeScalar::one()));
        terms.push((ps[0], MaybeScalar::Zero));
        assert_eq!(
            MaybePoint::lincomb_vartime_slice(&terms),
            crate::vartime::msm::wnaf(&terms),
            "{count} terms, mixed"
        );
    }
}

#[test]
fn interleaved_lincomb_handles_cancellation_and_collisions() {
    let p = MaybePoint::Valid(scalar(3).base_point_mul());
    let q = MaybePoint::Valid(scalar(4).base_point_mul());
    let one = MaybeScalar::one();
    let k = MaybeScalar::Valid(scalar(5));
    let cases: Vec<Vec<(MaybePoint, MaybeScalar)>> = vec![
        vec![(p, one), (p, -one)],
        vec![(p, one), (p, one)],
        vec![(p, k), (-p, k)],
        vec![(p, k), (p, k), (q, one)],
        vec![(p, k), (q, k), (p + q, -k)],
        vec![(MaybePoint::Infinity, k)],
        vec![(p, MaybeScalar::Zero)],
        vec![],
    ];
    for c in cases {
        assert_eq!(
            MaybePoint::lincomb_vartime_slice(&c),
            crate::vartime::msm::wnaf(&c),
            "{c:?}"
        );
    }
    assert_eq!(
        MaybePoint::lincomb_vartime([(p, one), (p, -one)]),
        MaybePoint::Infinity
    );
}

#[test]
fn forest_sums_match_each_list() {
    let lengths = [0usize, 1, 2, 3, 0, 7, 1, 16, 5, 33];
    let lists: Vec<Vec<MaybePoint>> = lengths
        .iter()
        .enumerate()
        .map(|(i, &n)| points(n, 300 + i as u64))
        .collect();
    let input = lists
        .iter()
        .map(|l| {
            l.iter()
                .map(|p| {
                    let a = super::trees::affine(&p.not_inf().unwrap());
                    (a.x, a.y)
                })
                .collect()
        })
        .collect();
    let got = super::trees::forest_sum(input).unwrap();
    for (list, sum) in lists.iter().zip(got) {
        let sum = sum
            .and_then(|a| super::trees::point(&a))
            .map_or(MaybePoint::Infinity, MaybePoint::Valid);
        assert_eq!(sum, MaybePoint::sum(list), "{} points", list.len());
    }
}

#[test]
fn forest_pippenger_matches_complete_formulas() {
    use crate::vartime::msm::{pippenger, pippenger_complete};
    let mut short = [0u8; 66];
    short[34..].copy_from_slice(&scalar(61).serialize()[34..]);
    let short = MaybeScalar::Valid(crate::backend::scalar_from_be(&short).unwrap());
    for (count, window) in [
        (1usize, 4usize),
        (2, 4),
        (9, 4),
        (40, 5),
        (130, 6),
        (600, 6),
        (600, 7),
    ] {
        let ps = points(count, 70 + count as u64);
        let mut terms: Vec<(MaybePoint, MaybeScalar)> = ps
            .iter()
            .enumerate()
            .map(|(i, p)| (*p, MaybeScalar::Valid(scalar(4000 + i as u64))))
            .collect();
        assert_eq!(
            pippenger(&terms, window),
            pippenger_complete(&terms, window),
            "{count} terms, window {window}"
        );
        for t in terms.iter_mut().step_by(2) {
            t.1 = short;
        }
        terms.push((MaybePoint::Infinity, MaybeScalar::one()));
        terms.push((ps[0], MaybeScalar::Zero));
        assert_eq!(
            pippenger(&terms, window),
            pippenger_complete(&terms, window),
            "{count} terms, window {window}, short"
        );
        assert_eq!(pippenger(&terms, window), crate::vartime::msm::wnaf(&terms));
    }
}

#[test]
fn forest_pippenger_falls_back_on_exceptional_sums() {
    use crate::vartime::msm::{pippenger, pippenger_complete};
    let p = MaybePoint::Valid(scalar(13).base_point_mul());
    let q = MaybePoint::Valid(scalar(14).base_point_mul());
    let k = MaybeScalar::Valid(scalar(15));
    let one = MaybeScalar::one();
    let mut many = vec![(p, k); 20];
    many.extend(points(30, 5).into_iter().map(|x| (x, k)));
    let cases: Vec<Vec<(MaybePoint, MaybeScalar)>> = vec![
        vec![(p, k), (p, k)],
        vec![(p, k), (-p, k)],
        vec![(p, k), (p, -k)],
        vec![(p, one), (q, one), (p + q, -one)],
        vec![(p, k), (q, k), (p + q, -k)],
        many,
        vec![],
        vec![(MaybePoint::Infinity, k)],
    ];
    for c in cases {
        for window in [4, 6] {
            assert_eq!(
                pippenger(&c, window),
                pippenger_complete(&c, window),
                "{c:?}"
            );
            assert_eq!(
                pippenger(&c, window),
                crate::vartime::msm::wnaf(&c),
                "{c:?}"
            );
        }
    }
}

#[test]
fn lincomb_with_generator_matches_separate_products() {
    let n = MaybeScalar::Valid(Scalar::max());
    let mut short = [0u8; 66];
    short[34..].copy_from_slice(&scalar(81).serialize()[34..]);
    let short = MaybeScalar::Valid(crate::backend::scalar_from_be(&short).unwrap());
    let mut split = [0u8; 66];
    split[32] = 1;
    let split = MaybeScalar::Valid(crate::backend::scalar_from_be(&split).unwrap());
    let ss = [
        split,
        split - MaybeScalar::one(),
        MaybeScalar::Zero,
        MaybeScalar::one(),
        MaybeScalar::two(),
        n,
        short,
        MaybeScalar::Valid(scalar(17)),
        MaybeScalar::Valid(scalar(18)),
    ];
    for count in [0usize, 1, 2, 3, 6] {
        let ps = points(count, 90 + count as u64);
        let terms: Vec<(MaybePoint, MaybeScalar)> = ps
            .iter()
            .enumerate()
            .map(|(i, p)| (*p, MaybeScalar::Valid(scalar(700 + i as u64))))
            .collect();
        for s in ss {
            assert_eq!(
                MaybePoint::lincomb_with_generator_vartime(s, &terms),
                s.base_point_mul_vartime() + crate::vartime::msm::wnaf(&terms),
                "{count} terms, {s:?}"
            );
        }
    }
}

#[test]
fn lincomb_with_generator_handles_cancellation() {
    let g = MaybePoint::Valid(Scalar::one().base_point_mul());
    let k = scalar(23);
    let p = MaybePoint::Valid(k.base_point_mul());
    let s = MaybeScalar::Valid(scalar(29));
    let one = MaybeScalar::one();
    let cases: Vec<(MaybeScalar, Vec<(MaybePoint, MaybeScalar)>)> = vec![
        (s, vec![(-g, s)]),
        (s, vec![(g, s)]),
        (one, vec![(-g, one)]),
        (MaybeScalar::Valid(k), vec![(-p, one)]),
        (MaybeScalar::Valid(k), vec![(p, -one)]),
        (s, vec![(p, s), (-p, s)]),
        (MaybeScalar::Valid(k) * s, vec![(-p, s)]),
        (MaybeScalar::Zero, vec![]),
        (s, vec![(MaybePoint::Infinity, s), (p, MaybeScalar::Zero)]),
    ];
    for (s, terms) in cases {
        assert_eq!(
            MaybePoint::lincomb_with_generator_vartime(s, &terms),
            s.base_point_mul_vartime() + crate::vartime::msm::wnaf(&terms),
            "{s:?} {terms:?}"
        );
    }
}

#[test]
fn point_tables_hold_odd_multiples() {
    let p = points(1, 120)[0].unwrap();
    let table = crate::vartime::PointTable::new(p);
    assert_eq!(table.point(), p);
    let parts = table.tables.len();
    assert!(parts >= 2);
    let step = super::trees::SPLIT_BYTES;
    for (part, entries) in table.tables.iter().enumerate() {
        let mut b = [0u8; 66];
        b[65 - part * step] = 1;
        let base = crate::backend::scalar_from_be(&b).unwrap();
        assert_eq!(entries.len(), 64);
        for (i, entry) in entries.iter().enumerate() {
            let k = MaybeScalar::Valid(base) * MaybeScalar::from(2 * i as u128 + 1);
            assert_eq!(
                Some(*entry),
                (k * p).into_option().map(|q| super::trees::affine(&q))
            );
        }
    }
}

#[test]
fn lincomb_with_tables_matches_separate_products() {
    let n = MaybeScalar::Valid(Scalar::max());
    let mut split = [0u8; 66];
    split[65 - 3 * super::trees::SPLIT_BYTES] = 1;
    let split = MaybeScalar::Valid(crate::backend::scalar_from_be(&split).unwrap());
    let mut short = [0u8; 66];
    short[34..].copy_from_slice(&scalar(82).serialize()[34..]);
    let short = MaybeScalar::Valid(crate::backend::scalar_from_be(&short).unwrap());
    let ks = [
        split,
        split - MaybeScalar::one(),
        MaybeScalar::Zero,
        MaybeScalar::one(),
        n,
        short,
        MaybeScalar::Valid(scalar(19)),
    ];
    let keys: Vec<crate::vartime::PointTable> = points(3, 130)
        .iter()
        .map(|p| crate::vartime::PointTable::new(p.unwrap()))
        .collect();
    for tabled in 0..=3 {
        for count in [0usize, 1, 2] {
            let ps = points(count, 140 + count as u64);
            let terms: Vec<(MaybePoint, MaybeScalar)> = ps
                .iter()
                .enumerate()
                .map(|(i, p)| (*p, MaybeScalar::Valid(scalar(800 + i as u64))))
                .collect();
            for (a, &s) in ks.iter().enumerate() {
                for &k in &ks {
                    let with: Vec<(&crate::vartime::PointTable, MaybeScalar)> = keys[..tabled]
                        .iter()
                        .enumerate()
                        .map(|(i, t)| (t, if i == 0 { k } else { ks[(a + i) % ks.len()] }))
                        .collect();
                    let all: Vec<(MaybePoint, MaybeScalar)> = with
                        .iter()
                        .map(|(t, k)| (MaybePoint::Valid(t.point()), *k))
                        .chain(terms.iter().copied())
                        .collect();
                    assert_eq!(
                        MaybePoint::lincomb_with_tables_vartime(s, &with, &terms),
                        s.base_point_mul_vartime() + crate::vartime::msm::wnaf(&all),
                        "{tabled} tables, {count} terms, {s:?}, {k:?}"
                    );
                }
            }
        }
    }
}

type Case<'a> = (
    MaybeScalar,
    &'a crate::vartime::PointTable,
    MaybeScalar,
    Vec<(MaybePoint, MaybeScalar)>,
);

#[test]
fn lincomb_with_tables_handles_cancellation() {
    let k = scalar(31);
    let p = k.base_point_mul();
    let table = crate::vartime::PointTable::new(p);
    let negated = crate::vartime::PointTable::new(-p);
    let s = MaybeScalar::Valid(scalar(37));
    let one = MaybeScalar::one();
    let cases: Vec<Case> = vec![
        (MaybeScalar::Valid(k), &negated, one, vec![]),
        (MaybeScalar::Valid(k) * s, &negated, s, vec![]),
        (
            MaybeScalar::Zero,
            &table,
            s,
            vec![(MaybePoint::Valid(-p), s)],
        ),
        (
            MaybeScalar::Zero,
            &table,
            s,
            vec![(MaybePoint::Valid(p), s)],
        ),
        (MaybeScalar::Zero, &table, MaybeScalar::Zero, vec![]),
        (s, &table, -one, vec![(MaybePoint::Valid(p), one)]),
    ];
    for (s, t, j, terms) in cases {
        let all: Vec<(MaybePoint, MaybeScalar)> =
            std::iter::once((MaybePoint::Valid(t.point()), j))
                .chain(terms.iter().copied())
                .collect();
        assert_eq!(
            MaybePoint::lincomb_with_tables_vartime(s, &[(t, j)], &terms),
            s.base_point_mul_vartime() + crate::vartime::msm::wnaf(&all),
            "{s:?} {j:?} {terms:?}"
        );
    }
}
