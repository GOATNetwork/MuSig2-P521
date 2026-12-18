//! The hash suite each curve backend signs with.
//!
//! Every protocol hash produces one of two things: a byte string one scalar
//! wide, or a scalar. A suite fixes how each is computed.
//!
//! | Suite [`ID`] | Curve | Byte output | Scalar output |
//! |---|---|---|---|
//! | `BIP327` | secp256k1 | BIP-340 tagged SHA-256, 32 bytes | the same, reduced mod `n` |
//! | `PQMuSig2-P384-SHA384-v0` | P-384 | `expand_message_xmd` with SHA-384, 48 bytes | `hash_to_field`, 72 bytes reduced mod `n` |
//! | `libp521/v4` | P-521 | libp521's framed SHAKE256 `D`, 66 bytes | `D(66, ...)` reduced mod `n` |
//!
//! The secp256k1 suite is BIP-327 unchanged, and its ID is never hashed. The
//! P-521 suite is libp521 draft 4: SHAKE256 over
//! `F("libp521/v4") || F("SHAKE256") || F(tag) || U64(L) || F(field_1) || ...`,
//! with `F(x) = U64(len(x)) || x`, one frame per [`TaggedHash::update`], and
//! libp521's tag names in place of BIP-327's. The P-384 suite is an RFC 9380
//! construction under the domain separation tag
//! `ID || "/" || tag`, where `tag` is one of the protocol tags in
//! [`crate::hash::tags`]. Their scalar outputs use RFC 9380's length
//! `L = ceil((ceil(log2(n)) + k) / 8)`, so the bias of the reduction is below
//! `2^-k` at the curve's security level `k`.
//!
//! Each suite is one file, `bip327.rs`, `p384.rs` or `p521.rs`, holding both
//! its hashes and its point conventions (parity, signing key and the encoding
//! of `R` and the key in a challenge). Exactly one is compiled in.
//!
//! `docs/CIPHERSUITES.md` at the repository root specifies the suites, and
//! `musig2/reference/suites.py` is an independent implementation that generates
//! their test vectors.

use secp::MaybeScalar;

use crate::widths;

pub use suite::ID;
#[cfg(feature = "p521")]
pub use suite::CHALLENGE_BYTES;

#[cfg(all(
    not(feature = "p384"),
    not(feature = "p521"),
    any(feature = "k256", feature = "secp256k1")
))]
#[path = "bip327.rs"]
mod suite;

#[cfg(feature = "p384")]
#[path = "p384.rs"]
mod suite;

#[cfg(feature = "p521")]
#[path = "p521.rs"]
mod suite;

pub(crate) use suite::{decode, encode, parity, signing_key};

/// The domain separation tag the P-384 suite hashes `tag` under: `ID || "/" || tag`.
#[cfg(feature = "p384")]
pub fn dst(tag: &[u8]) -> Vec<u8> {
    [ID.as_bytes(), b"/", tag].concat()
}

/// A protocol hash under the active suite, fed one field at a time.
///
/// Each [`update`](Self::update) is one field. The BIP-327 and P-384 suites
/// hash the fields concatenated, so splitting changes nothing there; the
/// P-521 suite frames each field with its length.
#[derive(Clone, Debug)]
pub struct TaggedHash {
    tag: &'static [u8],
    fields: Vec<Vec<u8>>,
}

impl TaggedHash {
    /// Starts a hash under `tag`, one of [`crate::hash::tags`] or, on P-521,
    /// a libp521 tag.
    pub fn new(tag: &'static [u8]) -> Self {
        TaggedHash { tag, fields: Vec::new() }
    }

    /// Appends one field.
    pub fn update(&mut self, bytes: &[u8]) -> &mut Self {
        self.fields.push(bytes.to_vec());
        self
    }

    /// The byte output, one scalar wide.
    pub fn to_bytes(&self) -> [u8; widths::HASH] {
        let mut out = [0u8; widths::HASH];
        out.copy_from_slice(&self.to_vec(widths::HASH));
        out
    }

    /// The byte output at `len` bytes. Only P-521 accepts a length other
    /// than the scalar width; libp521's key-list hash is 64 bytes.
    pub fn to_vec(&self, len: usize) -> Vec<u8> {
        suite::hash_to_bytes(self.tag, &self.fields, len)
    }

    /// The scalar output.
    pub fn to_scalar(&self) -> MaybeScalar {
        suite::hash_to_scalar(self.tag, &self.fields)
    }
}

#[cfg(all(test, any(feature = "p384", feature = "p521"), feature = "rand"))]
#[path = "../ct_tests.rs"]
mod ct_tests;
