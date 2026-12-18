//! Where the BIP-340 curves and P-521 differ in signing.
//!
//! secp256k1 and P-384 follow BIP-340: a signature commits to the X
//! coordinate of `R` and of the key, and the signer negates its secrets so
//! that both have even Y. P-521 follows libp521 draft 4: points are packed
//! with Y's parity, so nothing is negated and the challenge commits to the
//! packed encodings. Every parity decision and every challenge encoding in
//! the crate goes through this module.

use secp::{MaybePoint, Point};
use subtle::Choice;

use crate::widths;

/// The parity BIP-340 normalises away: Y's parity on the BIP-340 curves,
/// always even on P-521.
#[cfg(not(feature = "p521"))]
pub(crate) fn parity(p: &Point) -> Choice {
    p.parity()
}

#[cfg(feature = "p521")]
pub(crate) fn parity(_: &Point) -> Choice {
    Choice::from(0)
}

/// As [`parity`], for a point that may be infinity (even).
pub(crate) fn parity_maybe(p: impl Into<MaybePoint>) -> Choice {
    match p.into() {
        MaybePoint::Valid(p) => parity(&p),
        MaybePoint::Infinity => Choice::from(0),
    }
}

/// The key a signature verifies under: `lift_x(x(P))` on the BIP-340
/// curves, `P` itself on P-521.
#[cfg(not(feature = "p521"))]
pub(crate) fn signing_key(p: Point) -> Point {
    p.to_even_y()
}

#[cfg(feature = "p521")]
pub(crate) fn signing_key(p: Point) -> Point {
    p
}

/// How a signature and its challenge encode `R` and the key: X only on the
/// BIP-340 curves, packed on P-521. Infinity encodes as zeros.
#[cfg(not(feature = "p521"))]
pub(crate) fn encode(p: impl Into<MaybePoint>) -> [u8; widths::XONLY_PUBKEY] {
    p.into().serialize_xonly()
}

#[cfg(feature = "p521")]
pub(crate) fn encode(p: impl Into<MaybePoint>) -> [u8; widths::XONLY_PUBKEY] {
    p.into().serialize()
}

/// Recovers `R` from its signature encoding: `lift_x` on the BIP-340
/// curves, unpacking on P-521.
#[cfg(not(feature = "p521"))]
pub(crate) fn decode(
    bytes: &[u8; widths::XONLY_PUBKEY],
) -> Result<Point, secp::errors::InvalidPointBytes> {
    Point::lift_x(bytes)
}

#[cfg(feature = "p521")]
pub(crate) fn decode(
    bytes: &[u8; widths::XONLY_PUBKEY],
) -> Result<Point, secp::errors::InvalidPointBytes> {
    Point::try_from(&bytes[..])
}
