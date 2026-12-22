//! An adaptor point that cancels the nonce leaves the adapted nonce at
//! infinity. Infinity has no libp521 encoding: its 66 zero bytes are the
//! finite point with `x = 0`, so the challenge would not depend on the
//! adaptor point. Every adaptor path rejects it.

#![allow(non_snake_case)]

use musig2::errors::{SigningError, VerifyError};
use musig2::secp::{MaybePoint, MaybeScalar, Point, Scalar, G};
use musig2::{
    adaptor, compute_challenge_hash_tweak, verify_batch, AdaptorSignature, AggNonce,
    BatchVerificationRow, KeyAggContext, LiftedSignature, PartialSignature, PubNonce, SecNonce,
    SessionVerificationContext,
};

fn key(i: u128) -> Scalar {
    Scalar::try_from(i).unwrap()
}

/// Without the check, anyone could build this pre-signature for any key:
/// pick `s`, hash the zero bytes into `e`, and set `T = e*P - s*G`, `R = -T`.
#[test]
fn keyless_pre_signature_is_rejected() {
    let pubkey: Point = key(0xdead_beef).base_point_mul();
    let message = b"adaptor infinity";

    let e: MaybeScalar =
        compute_challenge_hash_tweak(&[0u8; musig2::widths::POINT], &pubkey, message);
    let s = MaybeScalar::from(key(12345));
    let T = e * pubkey - s * G;
    let forged = AdaptorSignature::new(-T, s);

    assert_eq!(
        adaptor::verify_single(pubkey, &forged, message, T),
        Err(VerifyError::BadSignature)
    );

    let honest: LiftedSignature = musig2::sign_solo(key(7), message, [1u8; 32]);
    let rows = [
        BatchVerificationRow::from_signature(key(7).base_point_mul(), message, honest),
        BatchVerificationRow::from_adaptor_signature(pubkey, message, forged, T),
    ];
    assert_eq!(verify_batch(&rows[..1]), Ok(()));
    assert_eq!(verify_batch(&rows), Err(VerifyError::BadSignature));
}

#[test]
fn session_whose_adaptor_cancels_the_final_nonce_is_rejected() {
    let seckeys = [key(11), key(22), key(33)];
    let pubkeys: Vec<Point> = seckeys.iter().map(|k| k.base_point_mul()).collect();
    let ctx = KeyAggContext::new(pubkeys.clone()).unwrap();
    let message = b"adaptor infinity";

    let secnonces: Vec<SecNonce> = seckeys
        .iter()
        .enumerate()
        .map(|(i, k)| SecNonce::build_with_seckey([i as u8 + 1; 32], *k).build())
        .collect();
    let pubnonces: Vec<PubNonce> = secnonces.iter().map(|n| n.public_nonce()).collect();
    let aggnonce = AggNonce::sum(&pubnonces);

    let aggregated: Point = ctx.aggregated_pubkey();
    let b: MaybeScalar = aggnonce.nonce_coefficient(aggregated, message);
    let final_nonce: Point = aggnonce.final_nonce(b);
    let cancelling = -final_nonce;

    for (seckey, secnonce) in seckeys.iter().zip(secnonces) {
        let signed: Result<PartialSignature, _> =
            adaptor::sign_partial(&ctx, *seckey, secnonce, &aggnonce, cancelling, message);
        assert_eq!(signed, Err(SigningError::InfiniteAdaptedNonce));
    }

    assert!(SessionVerificationContext::new(&ctx, &aggnonce, cancelling, message).is_err());
    assert_eq!(
        adaptor::verify_partial(
            &ctx,
            MaybeScalar::one(),
            &aggnonce,
            cancelling,
            pubkeys[0],
            &pubnonces[0],
            message,
        ),
        Err(VerifyError::BadSignature)
    );
    assert_eq!(
        adaptor::aggregate_partial_signatures(
            &ctx,
            &aggnonce,
            cancelling,
            [MaybeScalar::one(); 3],
            message,
        ),
        Err(VerifyError::BadSignature)
    );

    // Any other adaptor point still works.
    assert!(SessionVerificationContext::new(&ctx, &aggnonce, Point::generator(), message).is_ok());
    assert!(
        SessionVerificationContext::new(&ctx, &aggnonce, MaybePoint::Infinity, message).is_ok()
    );
}
