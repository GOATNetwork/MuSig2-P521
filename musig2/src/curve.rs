//! P-521 signing conventions: packed points retain parity and signing keys
//! are used without Y-coordinate normalization.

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
