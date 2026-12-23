//! The comb against RustCrypto's `k·G`.

use crate::backend::scalar_from_be;
use crate::{MaybeScalar, Point, Scalar};

fn reference(k: &Scalar) -> Point {
    Point::from(p521::PublicKey::from_secret_scalar(&k.inner))
}

fn power(bit: usize) -> MaybeScalar {
    let mut b = [0u8; 66];
    b[65 - bit / 8] = 1 << (bit % 8);
    MaybeScalar::Valid(scalar_from_be(&b).unwrap())
}

fn check(k: MaybeScalar) {
    if let MaybeScalar::Valid(k) = k {
        assert_eq!(super::comb::base_mul(&k), reference(&k), "{k:?}");
    }
}

#[test]
fn comb_matches_reference_near_boundaries() {
    let one = MaybeScalar::one();
    let n_minus_1 = MaybeScalar::Valid(Scalar::max());
    let half = MaybeScalar::Valid(Scalar::half_order());
    let mut bases = vec![MaybeScalar::Zero, n_minus_1 + one, half, half + one];
    for bit in [0, 1, 2, 12, 13, 64, 259, 260, 261, 518, 519, 520] {
        bases.push(power(bit));
        bases.push(-power(bit));
    }
    let low = power(520) - one;
    bases.push(low);
    bases.push(-low);
    for base in bases {
        for d in 0..6u128 {
            check(base + MaybeScalar::from(d));
            check(base - MaybeScalar::from(d));
        }
    }
}

#[test]
fn comb_matches_reference_on_patterns() {
    for byte in [0x00u8, 0xff, 0xaa, 0x55, 0x0f, 0xf0, 0x81] {
        for top in 0..=1u8 {
            for last in [0u8, 1, 2, 0xfe, 0xff] {
                let mut b = [byte; 66];
                b[0] = top;
                b[65] = last;
                if let Some(k) = scalar_from_be(&b) {
                    check(MaybeScalar::Valid(k));
                    check(-MaybeScalar::Valid(k));
                }
            }
        }
    }
}

#[test]
fn comb_matches_reference_on_many_scalars() {
    let mut state = 0x0123_4567_89ab_cdefu64;
    for _ in 0..400 {
        let mut b = [0u8; 66];
        for x in b.iter_mut() {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            *x = (state >> 33) as u8;
        }
        b[0] &= 1;
        let k = Scalar::reduce_from(&b);
        check(MaybeScalar::Valid(k));
        check(MaybeScalar::Valid(k) + MaybeScalar::one());
    }
}
