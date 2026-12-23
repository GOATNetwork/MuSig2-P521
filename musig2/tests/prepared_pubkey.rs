//! A prepared key accepts and rejects exactly what the plain key does.

#![allow(non_snake_case)]

use musig2::secp::{MaybePoint, MaybeScalar, Point, Scalar, G};
use musig2::{
    adaptor, compute_challenge_hash_tweak, sign_solo, verify_single, verify_single_prepared,
    AdaptorSignature, CompactSignature, KeyAggContext, LiftedSignature, PreparedPubkey,
};

fn key(i: u128) -> Scalar {
    Scalar::try_from(i.wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835)).unwrap()
}

fn same(pubkey: Point, prepared: &PreparedPubkey, sig: CompactSignature, message: &[u8]) {
    let plain = verify_single(pubkey, sig, message);
    assert_eq!(verify_single_prepared(prepared, sig, message), plain);
}

#[test]
fn prepared_key_matches_plain_key() {
    for i in 1..12u128 {
        let d = key(i);
        let pubkey = d.base_point_mul();
        let prepared = PreparedPubkey::new(pubkey);
        assert_eq!(prepared.pubkey::<Point>(), pubkey);
        let other = PreparedPubkey::new(key(i + 100).base_point_mul());
        for m in 0..8u32 {
            let message = m.to_be_bytes();
            let sig: CompactSignature = sign_solo(d, message, [i as u8; 32]);
            verify_single_prepared(&prepared, sig, message).unwrap();
            same(pubkey, &prepared, sig, &message);
            same(pubkey, &prepared, sig, b"another message");
            assert!(verify_single_prepared(&other, sig, message).is_err());
            for s in [
                MaybeScalar::Zero,
                MaybeScalar::one(),
                -MaybeScalar::one(),
                sig.s + MaybeScalar::one(),
                -sig.s,
            ] {
                same(pubkey, &prepared, CompactSignature { s, ..sig }, &message);
            }
            let mut rx = sig.rx;
            rx[rx.len() - 1] ^= 1;
            same(pubkey, &prepared, CompactSignature { rx, ..sig }, &message);
        }
    }
}

/// `R = sG - eD` at infinity, and `R` with `x = 0`, are rejected by both.
#[test]
fn prepared_key_rejects_what_plain_key_rejects() {
    let d = key(5);
    let pubkey = d.base_point_mul();
    let prepared = PreparedPubkey::new(pubkey);
    let message = b"edge";
    let rx = [0u8; musig2::widths::XONLY_PUBKEY];
    let e: MaybeScalar = compute_challenge_hash_tweak(&rx, &pubkey, message);
    for s in [e * d, MaybeScalar::Zero, e * d + MaybeScalar::one()] {
        let sig = CompactSignature { rx, s };
        same(pubkey, &prepared, sig, message);
        assert!(verify_single_prepared(&prepared, sig, message).is_err());
    }
}

#[test]
fn prepared_aggregated_key_verifies_many_messages() {
    let seckeys: Vec<Scalar> = (1..=4).map(key).collect();
    let ctx = KeyAggContext::new(seckeys.iter().map(|k| k.base_point_mul()))
        .unwrap()
        .with_plain_tweak(key(77))
        .unwrap();
    let q: Point = ctx.aggregated_pubkey();
    let prepared = PreparedPubkey::from(q);
    let aggregated: Scalar = ctx.aggregated_seckey(seckeys.iter().copied()).unwrap();
    for m in 0..20u32 {
        let sig: LiftedSignature = sign_solo(aggregated, m.to_be_bytes(), [9u8; 32]);
        verify_single(q, sig, m.to_be_bytes()).unwrap();
        verify_single_prepared(&prepared, sig, m.to_be_bytes()).unwrap();
        assert!(verify_single_prepared(&prepared, sig, (m + 1).to_be_bytes()).is_err());
    }
}

#[test]
fn prepared_key_matches_plain_key_for_adaptor_signatures() {
    let d = key(3);
    let pubkey = d.base_point_mul();
    let prepared = PreparedPubkey::new(pubkey);
    let message = b"adaptor";
    for i in 1..6u128 {
        let t = key(i + 40);
        let T = t.base_point_mul();
        let pre: AdaptorSignature = adaptor::sign_solo(d, message, [i as u8; 32], T);
        adaptor::verify_single_prepared(&prepared, &pre, message, T).unwrap();
        for (point, msg) in [
            (MaybePoint::from(T), &message[..]),
            (T + G, &message[..]),
            (MaybePoint::Infinity, &message[..]),
            (MaybePoint::from(T), &b"other"[..]),
        ] {
            assert_eq!(
                adaptor::verify_single_prepared(&prepared, &pre, msg, point),
                adaptor::verify_single(pubkey, &pre, msg, point),
            );
        }
        let sig: LiftedSignature = pre.adapt(t).unwrap();
        verify_single_prepared(&prepared, sig, message).unwrap();
    }

    let e: MaybeScalar =
        compute_challenge_hash_tweak(&[0u8; musig2::widths::POINT], &pubkey, message);
    let s = MaybeScalar::from(key(12345));
    let T = e * pubkey - s * G;
    let forged = AdaptorSignature::new(-T, s);
    assert_eq!(
        adaptor::verify_single_prepared(&prepared, &forged, message, T),
        adaptor::verify_single(pubkey, &forged, message, T),
    );
    assert!(adaptor::verify_single_prepared(&prepared, &forged, message, T).is_err());
}
