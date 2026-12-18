//! Where the BIP-340 curves and P-521 differ in signing.
//!
//! secp256k1 and P-384 follow BIP-340: a signature commits to the X
//! coordinate of `R` and of the key, and the signer negates its secrets so
//! that both have even Y. P-521 follows libp521 draft 4: points are packed
//! with Y's parity, so nothing is negated and the challenge commits to the
//! packed encodings. Every parity decision and every challenge encoding in
//! the crate goes through this module; the definitions live with each suite
//! in [`crate::ciphersuite`].

use secp::MaybePoint;
use subtle::Choice;

pub(crate) use crate::ciphersuite::{decode, encode, parity, signing_key};

/// As [`parity`], for a point that may be infinity (even).
pub(crate) fn parity_maybe(p: impl Into<MaybePoint>) -> Choice {
    match p.into() {
        MaybePoint::Valid(p) => parity(&p),
        MaybePoint::Infinity => Choice::from(0),
    }
}
