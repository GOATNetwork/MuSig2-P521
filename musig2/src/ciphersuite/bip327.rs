//! BIP-327 on secp256k1: BIP-340 tagged SHA-256 and X-only points.

use crate::widths;
use secp::{MaybePoint, MaybeScalar, Point};
use subtle::Choice;
use crate::hash::{Sha256Hasher, TaggedHashState};

/// The active suite's ID.
pub const ID: &str = "BIP327";

pub(super) fn hash_to_bytes(tag: &'static [u8], fields: &[Vec<u8>], len: usize) -> Vec<u8> {
    assert_eq!(len, widths::HASH, "BIP-327 hashes are 32 bytes");
    let mut state = TaggedHashState::new(Sha256Hasher, tag, widths::HASH);
    state.update(&fields.concat());
    state.finalize_array::<{ widths::HASH }>().to_vec()
}

pub(super) fn hash_to_scalar(tag: &'static [u8], fields: &[Vec<u8>]) -> MaybeScalar {
    let mut out = [0u8; widths::HASH];
    out.copy_from_slice(&hash_to_bytes(tag, fields, widths::HASH));
    MaybeScalar::reduce_from(&out)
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
