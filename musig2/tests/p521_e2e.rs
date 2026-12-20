//! P-521 signing, verification, and wire widths.

use musig2::secp::Scalar;
use musig2::LiftedSignature;

#[test]
fn solo_sign_and_verify_on_p521() {
    let seckey = Scalar::random(&mut rand::rngs::OsRng);
    let message = b"p521 end-to-end";

    let lifted: LiftedSignature = musig2::sign_solo(seckey, message, &mut rand::rngs::OsRng);
    let sig = musig2::CompactSignature::from(lifted);
    let pubkey = seckey.base_point_mul();

    assert!(
        musig2::verify_single(pubkey, sig, message).is_ok(),
        "solo P-521 signature failed to verify"
    );
}

#[test]
fn wrong_message_is_rejected_on_p521() {
    let seckey = Scalar::random(&mut rand::rngs::OsRng);
    let lifted: LiftedSignature =
        musig2::sign_solo(seckey, b"correct message", &mut rand::rngs::OsRng);
    let sig = musig2::CompactSignature::from(lifted);
    let pubkey = seckey.base_point_mul();

    assert!(
        musig2::verify_single(pubkey, sig, b"wrong message").is_err(),
        "signature verified under the wrong message"
    );
}

#[test]
fn wrong_key_is_rejected_on_p521() {
    let seckey = Scalar::random(&mut rand::rngs::OsRng);
    let other = Scalar::random(&mut rand::rngs::OsRng);
    let lifted: LiftedSignature = musig2::sign_solo(seckey, b"message", &mut rand::rngs::OsRng);
    let sig = musig2::CompactSignature::from(lifted);

    assert!(
        musig2::verify_single(other.base_point_mul(), sig, b"message").is_err(),
        "signature verified under the wrong public key"
    );
}

#[test]
fn widths_are_p521() {
    assert_eq!(musig2::widths::SCALAR, 66);
    assert_eq!(musig2::widths::POINT, 66);
    assert_eq!(musig2::widths::SEC_NONCE, 198);
    assert_eq!(musig2::widths::PUB_NONCE, 132);
    assert_eq!(musig2::widths::NONCE_SEED, 32);
    assert_eq!(musig2::widths::PARTIAL_SIG, 66);
    assert_eq!(musig2::widths::SIGNATURE, 132);
    assert_eq!(musig2::widths::HASH, 66);
    assert_eq!(musig2::widths::order_bits(), 521);
}

#[test]
fn signature_is_132_bytes_on_p521() {
    let seckey = Scalar::random(&mut rand::rngs::OsRng);
    let lifted: LiftedSignature = musig2::sign_solo(seckey, b"width check", &mut rand::rngs::OsRng);
    let compact = musig2::CompactSignature::from(lifted);
    assert_eq!(compact.serialize().len(), musig2::widths::SIGNATURE);
    assert_eq!(
        compact.serialize().len(),
        132,
        "P-521 signature should be 132 bytes"
    );
}
