//! libp521 on P-521: framed SHAKE256 and packed points.
//!
//! Draft 4 (`libp521/v4`) by default. With the `p521-short-challenge`
//! feature, Draft 5 (`libp521/v5`): the profile ID changes, and the Schnorr
//! challenge is a 32-byte draw read as a 256-bit integer, which is below `n`
//! and so is used unreduced. Every other draw stays 66 bytes. Signatures,
//! keys and nonces of the two drafts are not interchangeable.

use crate::widths;
use secp::{MaybePoint, MaybeScalar, Point};
use sha3::digest::{ExtendableOutput as _, Update as _, XofReader as _};
use subtle::Choice;

/// The active suite's ID, libp521's profile.
#[cfg(not(feature = "p521-short-challenge"))]
pub const ID: &str = "libp521/v4";

/// The active suite's ID, libp521's profile.
#[cfg(feature = "p521-short-challenge")]
pub const ID: &str = "libp521/v5";

/// The width of the Schnorr challenge draw: 66 bytes reduced mod `n` in
/// Draft 4, 32 bytes unreduced in Draft 5.
#[cfg(not(feature = "p521-short-challenge"))]
pub const CHALLENGE_BYTES: usize = widths::HASH;

/// The width of the Schnorr challenge draw: 66 bytes reduced mod `n` in
/// Draft 4, 32 bytes unreduced in Draft 5.
#[cfg(feature = "p521-short-challenge")]
pub const CHALLENGE_BYTES: usize = 32;

/// libp521's name for each protocol hash. Tags without a BIP-327
/// counterpart are libp521's own and pass through.
fn label(tag: &'static [u8]) -> &'static [u8] {
    use crate::hash::tags::*;
    match tag {
        t if t == KEYAGG_LIST => b"musig/list",
        t if t == KEYAGG_COEFF => b"musig/weight",
        t if t == MUSIG_NONCECOEF => b"musig/binding",
        t if t == BIP0340_CHALLENGE => b"schnorr/challenge",
        t if t == BIP0340_AUX => b"schnorr/aux",
        t if t == BIP0340_NONCE => b"schnorr/nonce",
        t => t,
    }
}

fn frame(xof: &mut sha3::Shake256, data: &[u8]) {
    xof.update(&(data.len() as u64).to_be_bytes());
    xof.update(data);
}

/// libp521's `D(len, tag, fields...)`.
fn hash_to_bytes(tag: &'static [u8], fields: &[Vec<u8>], len: usize) -> Vec<u8> {
    let mut xof = sha3::Shake256::default();
    frame(&mut xof, ID.as_bytes());
    frame(&mut xof, b"SHAKE256");
    frame(&mut xof, label(tag));
    xof.update(&(len as u64).to_be_bytes());
    for field in fields {
        frame(&mut xof, field);
    }
    let mut out = vec![0u8; len];
    xof.finalize_xof().read(&mut out);
    out
}

/// libp521's `H`: `D(66, ...)` as a big-endian integer, reduced mod n.
///
/// In Draft 5 the challenge is instead `D(32, ...)` as a 256-bit integer.
fn hash_to_scalar(tag: &'static [u8], fields: &[Vec<u8>]) -> MaybeScalar {
    if CHALLENGE_BYTES != widths::HASH && tag == crate::hash::tags::BIP0340_CHALLENGE {
        let mut out = [0u8; widths::HASH];
        out[widths::HASH - CHALLENGE_BYTES..].copy_from_slice(&hash_to_bytes(
            tag,
            fields,
            CHALLENGE_BYTES,
        ));
        // Below 2^256 < n, so the encoding is already canonical.
        use p521::elliptic_curve::PrimeField as _;
        let mut repr = p521::FieldBytes::default();
        repr.copy_from_slice(&out);
        return MaybeScalar::from(
            p521::Scalar::from_repr(repr).expect("a 256-bit integer is below n"),
        );
    }
    let mut out = [0u8; widths::HASH];
    out.copy_from_slice(&hash_to_bytes(tag, fields, widths::HASH));
    MaybeScalar::from(reduce(&out))
}

/// Reduces 66 bytes modulo the group order, over all 528 bits.
pub(crate) fn reduce(bytes: &[u8; 66]) -> p521::Scalar {
    use p521::elliptic_curve::bigint::{NonZero, U576};
    use p521::elliptic_curve::{Curve as _, PrimeField as _};
    let mut wide = [0u8; 72];
    wide[6..].copy_from_slice(bytes);
    let n = NonZero::new(*p521::NistP521::ORDER.as_ref()).unwrap();
    let r = U576::from_be_slice(&wide).rem(&n);
    let mut repr = p521::FieldBytes::default();
    repr.copy_from_slice(&r.to_be_bytes()[6..]);
    p521::Scalar::from_repr(repr).unwrap()
}

// Points: parity, the signing key and the signature encoding of R and P.

/// Always even: libp521 never negates.
pub(crate) fn parity(_: &Point) -> Choice {
    Choice::from(0)
}

/// The key itself: libp521 does not normalise Y.
pub(crate) fn signing_key(p: Point) -> Point {
    p
}

/// The packed encoding, which carries Y's parity.
pub(crate) fn encode(p: impl Into<MaybePoint>) -> [u8; widths::XONLY_PUBKEY] {
    p.into().serialize()
}

/// Unpacks a packed point.
pub(crate) fn decode(
    bytes: &[u8; widths::XONLY_PUBKEY],
) -> Result<Point, secp::errors::InvalidPointBytes> {
    Point::try_from(&bytes[..])
}

/// A protocol hash under the active suite, fed one field at a time.
///
/// Each [`update`](Self::update) appends one length-prefixed field.
#[derive(Clone, Debug)]
pub struct TaggedHash {
    tag: &'static [u8],
    fields: Vec<Vec<u8>>,
}

impl TaggedHash {
    /// Starts a hash under `tag`, one of [`crate::hash::tags`] or, on P-521,
    /// a libp521 tag.
    pub fn new(tag: &'static [u8]) -> Self {
        TaggedHash {
            tag,
            fields: Vec::new(),
        }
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

    /// The byte output at `len` bytes; libp521's key-list hash is 64 bytes.
    pub fn to_vec(&self, len: usize) -> Vec<u8> {
        hash_to_bytes(self.tag, &self.fields, len)
    }

    /// The scalar output.
    pub fn to_scalar(&self) -> MaybeScalar {
        hash_to_scalar(self.tag, &self.fields)
    }
}

#[cfg(all(test, feature = "rand"))]
#[path = "ct_tests.rs"]
mod ct_tests;
