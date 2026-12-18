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
//! `docs/CIPHERSUITES.md` at the repository root specifies the suites, and
//! `musig2/reference/suites.py` is an independent implementation that generates
//! their test vectors.

use secp::MaybeScalar;

use crate::widths;

pub use suite::ID;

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

#[cfg(all(
    not(feature = "p384"),
    not(feature = "p521"),
    any(feature = "k256", feature = "secp256k1")
))]
mod suite {
    use super::{widths, MaybeScalar};
    use crate::hash::{Sha256Hasher, TaggedHashState};

    /// The active suite's ID.
    pub const ID: &str = "BIP327";

    pub fn hash_to_bytes(tag: &'static [u8], fields: &[Vec<u8>], len: usize) -> Vec<u8> {
        assert_eq!(len, widths::HASH, "BIP-327 hashes are 32 bytes");
        let mut state = TaggedHashState::new(Sha256Hasher, tag, widths::HASH);
        state.update(&fields.concat());
        state.finalize_array::<{ widths::HASH }>().to_vec()
    }

    pub fn hash_to_scalar(tag: &'static [u8], fields: &[Vec<u8>]) -> MaybeScalar {
        let mut out = [0u8; widths::HASH];
        out.copy_from_slice(&hash_to_bytes(tag, fields, widths::HASH));
        MaybeScalar::reduce_from(&out)
    }
}

#[cfg(feature = "p384")]
mod suite {
    use super::{dst, widths, MaybeScalar};
    use p384::hash2curve::{hash_to_field, ExpandMsg, ExpandMsgXmd, Expander};

    type Expand = ExpandMsgXmd<sha2::Sha384>;

    /// The active suite's ID.
    pub const ID: &str = "PQMuSig2-P384-SHA384-v0";

    pub fn hash_to_bytes(tag: &'static [u8], fields: &[Vec<u8>], len: usize) -> Vec<u8> {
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

    pub fn hash_to_scalar(tag: &'static [u8], fields: &[Vec<u8>]) -> MaybeScalar {
        let msg = fields.concat();
        let msg: &[u8] = &msg;
        let dst = dst(tag);
        let dsts = [dst.as_slice()];
        use p384::elliptic_curve::consts::{U24, U72};
        let out: [p384::Scalar; 1] = hash_to_field::<1, Expand, U24, p384::Scalar, U72>(&[msg], &dsts)
            .expect("hash_to_field accepts a 72-byte expansion and a short DST");
        MaybeScalar::from(out[0])
    }
}

#[cfg(feature = "p521")]
mod suite {
    use super::{widths, MaybeScalar};
    use sha3::digest::{ExtendableOutput as _, Update as _, XofReader as _};

    /// The active suite's ID, libp521's profile.
    pub const ID: &str = "libp521/v4";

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
    pub fn hash_to_bytes(tag: &'static [u8], fields: &[Vec<u8>], len: usize) -> Vec<u8> {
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
    pub fn hash_to_scalar(tag: &'static [u8], fields: &[Vec<u8>]) -> MaybeScalar {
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
}

#[cfg(all(test, any(feature = "p384", feature = "p521"), feature = "rand"))]
#[path = "ct_tests.rs"]
mod ct_tests;
