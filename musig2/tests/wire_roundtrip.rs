//! Serialization round-trips for every wire type, on every backend.
//!
//! This test exists because a fifth defect was found only by accident: a
//! scratch program that printed a nonce panicked inside `PubNonce::to_bytes`,
//! because `PUB_NONCE_SIZE` assumed a compressed point (67 bytes on P-521)
//! while `Point::serialize` returned the crate's uncompressed default (133).
//!
//! No existing test caught it, because no test serialized a `PubNonce`. The
//! protocol itself never needed to -- `PubNonce` is passed by value within a
//! process -- so the encode/decode path was simply unexercised.
//!
//! Every fixed-length wire type now gets a round-trip check, so a width
//! mismatch anywhere fails loudly rather than at first use.

use musig2::secp::{Point, Scalar};
use musig2::{BinaryEncoding, PubNonce, SecNonce};

/// A public nonce must survive encode then decode, on any backend.
#[test]
fn pubnonce_round_trips() {
    let secnonce = SecNonce::build_with_seckey(&mut rand::rngs::OsRng, Scalar::one()).build();
    let pubnonce = secnonce.public_nonce();

    let bytes = pubnonce.to_bytes();
    assert_eq!(
        bytes.len(),
        musig2::PUB_NONCE_SIZE,
        "serialized length must equal PUB_NONCE_SIZE"
    );

    let decoded = PubNonce::from_bytes(&bytes).expect("PubNonce decode failed");
    assert_eq!(
        decoded.to_bytes().to_vec(),
        bytes.to_vec(),
        "PubNonce did not survive a round trip"
    );
}

/// A secret nonce must survive encode then decode.
#[test]
fn secnonce_round_trips() {
    let secnonce = SecNonce::build_with_seckey(&mut rand::rngs::OsRng, Scalar::one()).build();

    let bytes = secnonce.to_bytes();
    assert_eq!(bytes.len(), musig2::SEC_NONCE_SIZE);

    let decoded = SecNonce::from_bytes(&bytes).expect("SecNonce decode failed");
    assert_eq!(decoded.to_bytes().to_vec(), bytes.to_vec());
}

/// A point must serialize to exactly `widths::POINT` bytes.
///
/// This is the invariant whose violation caused the fifth defect. secp256k1
/// gives 33 = 1 + 32 and P-384 49 = 1 + 48, compressed SEC1. P-521 gave 133
/// until it was switched to the compressed form, and now gives 66: libp521's
/// packed form, with Y's parity in a spare bit of X.
#[test]
fn point_serializes_to_point_width() {
    let g = Point::generator();
    let bytes = g.serialize();
    assert_eq!(
        bytes.len(),
        musig2::widths::POINT,
        "Point::serialize must return widths::POINT bytes"
    );

    // Packed: only the parity bit and X's high bit may be set.

    assert_eq!(
        bytes[0] & 0x7e,
        0,
        "spare bits must be clear, got {:#04x}",
        bytes[0]
    );
}

/// An x-only public key must serialize to exactly `SCALAR` bytes.
#[test]
fn xonly_serializes_to_scalar() {
    let seckey = Scalar::random(&mut rand::rngs::OsRng);
    let point: Point = seckey.base_point_mul();
    assert_eq!(point.serialize_xonly().len(), musig2::widths::SCALAR);
}

/// A scalar must serialize to exactly `SCALAR` bytes.
#[test]
fn scalar_serializes_to_scalar() {
    let s = Scalar::random(&mut rand::rngs::OsRng);
    assert_eq!(s.serialize().len(), musig2::widths::SCALAR);
}
/// A key aggregation context, plain and tweaked, must survive encode then
/// decode. Its encoding once hard-coded secp256k1's 32- and 33-byte widths.
#[test]
fn key_agg_ctx_round_trips() {
    use musig2::KeyAggContext;

    let key = |i: u8| {
        let mut b = [0u8; musig2::widths::SCALAR];
        b[b.len() - 1] = i;
        Scalar::try_from(b).unwrap()
    };
    let pubkeys: Vec<Point> = [3u8, 5, 7]
        .iter()
        .map(|&i| key(i).base_point_mul())
        .collect();
    let plain = KeyAggContext::new(pubkeys).unwrap();
    let tweaked = plain.clone().with_plain_tweak(key(9)).unwrap();

    for ctx in [plain, tweaked] {
        let bytes = ctx.to_bytes();
        assert_eq!(KeyAggContext::from_bytes(&bytes).unwrap(), ctx);
        assert_eq!(format!("{:x}", ctx).parse::<KeyAggContext>().unwrap(), ctx);
        assert!(KeyAggContext::from_bytes(&bytes[..bytes.len() - 1]).is_err());

        for header in 0u8..=255 {
            let mut other = bytes.clone();
            other[0] = header;
            match KeyAggContext::from_bytes(&other) {
                Ok(decoded) => {
                    assert_eq!(header, bytes[0]);
                    assert_eq!(
                        decoded.aggregated_pubkey::<Point>(),
                        ctx.aggregated_pubkey::<Point>()
                    );
                }
                Err(_) => assert_ne!(header, bytes[0]),
            }
        }
    }
}
