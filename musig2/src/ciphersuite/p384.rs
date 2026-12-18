//! The experimental P-384 suite: RFC 9380 hashing under BIP-340 point
//! conventions (X-only, even Y).

use super::dst;
use crate::widths;
use secp::{MaybePoint, MaybeScalar, Point};
use subtle::Choice;
use p384::hash2curve::{hash_to_field, ExpandMsg, ExpandMsgXmd, Expander};

type Expand = ExpandMsgXmd<sha2::Sha384>;

/// The active suite's ID.
pub const ID: &str = "PQMuSig2-P384-SHA384-v0";

pub(super) fn hash_to_bytes(tag: &'static [u8], fields: &[Vec<u8>], len: usize) -> Vec<u8> {
    assert_eq!(len, widths::HASH, "P-384 suite hashes are 48 bytes");
    let msg = fields.concat();
    let dst = dst(tag);
    let dsts = [dst.as_slice()];
    let mut out = vec![0u8; widths::HASH];
    let len = core::num::NonZeroU16::new(widths::HASH as u16).expect("48 is nonzero");
    <Expand as ExpandMsg<p384::elliptic_curve::consts::U24>>::expand_message(&[&msg], &dsts, len)
        .expect("expand_message_xmd accepts a 48-byte output and a short DST")
        .fill_bytes(&mut out)
        .expect("the expander holds exactly 48 bytes");
    out
}

pub(super) fn hash_to_scalar(tag: &'static [u8], fields: &[Vec<u8>]) -> MaybeScalar {
    let msg = fields.concat();
    let msg: &[u8] = &msg;
    let dst = dst(tag);
    let dsts = [dst.as_slice()];
    use p384::elliptic_curve::consts::{U24, U72};
    let out: [p384::Scalar; 1] = hash_to_field::<1, Expand, U24, p384::Scalar, U72>(&[msg], &dsts)
        .expect("hash_to_field accepts a 72-byte expansion and a short DST");
    MaybeScalar::from(out[0])
}

// Points: parity, the signing key and the signature encoding of R and P.

/// The parity BIP-340 normalises away: Y's parity on the BIP-340 curves,
/// always even on P-521.
pub(crate) fn parity(p: &Point) -> Choice {
    p.parity()
}

/// The key a signature verifies under: `lift_x(x(P))` on the BIP-340
/// curves, `P` itself on P-521.
pub(crate) fn signing_key(p: Point) -> Point {
    p.to_even_y()
}

/// How a signature and its challenge encode `R` and the key: X only on the
/// BIP-340 curves, packed on P-521. Infinity encodes as zeros.
pub(crate) fn encode(p: impl Into<MaybePoint>) -> [u8; widths::XONLY_PUBKEY] {
    p.into().serialize_xonly()
}

/// Recovers `R` from its signature encoding: `lift_x` on the BIP-340
/// curves, unpacking on P-521.
pub(crate) fn decode(
    bytes: &[u8; widths::XONLY_PUBKEY],
) -> Result<Point, secp::errors::InvalidPointBytes> {
    Point::lift_x(bytes)
}
