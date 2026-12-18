//! Schnorr, adaptor signatures and MuSig2 over P-521, following the
//! libp521 draft 4 specification (profile `libp521/v4`).
//!
//! This is the scheme proposed for Waystone's P-521 key type, specified at
//! <https://github.com/Roasbeef/libp521/blob/codex/packed66/docs/wiki/specs/packed.md>.
//! It differs from this crate's BIP-327-shaped API in every hash and encoding:
//!
//! * Points are packed into 66 bytes: the big-endian x coordinate, with the
//!   parity of y in bit 527. Keys are not x-only, so no parity is tracked.
//! * Every hash is SHAKE256 over a length-framed transcript that starts with
//!   the profile and tag. A scalar is 66 output bytes reduced modulo n.
//! * Key aggregation gives the key at roster index 1 the weight one, and
//!   tweaks are additive only.
//! * A signature is `C(R) || S(s)`, 132 bytes.
//!
//! The module is self-contained and uses the `p521` crate directly. Its test
//! vectors are libp521's `testdata/packed66`, replayed byte for byte in
//! `tests/libp521_vectors.rs`.

use p521::elliptic_curve::{
    bigint::{Encoding as _, NonZero, U576},
    group::Group as _,
    sec1::{FromEncodedPoint as _, ToEncodedPoint as _},
    Curve as _, PrimeField as _,
};
use p521::{AffinePoint, EncodedPoint, FieldBytes, NistP521, ProjectivePoint, Scalar};
use sha3::digest::{ExtendableOutput as _, Update as _, XofReader as _};
use zeroize::Zeroize as _;

/// The profile identifier hashed into every transcript.
pub const PROFILE: &[u8] = b"libp521/v4";
/// The expansion primitive's identifier.
pub const PRIMITIVE: &[u8] = b"SHAKE256";

/// Bytes in a scalar or a packed point.
pub const SCALAR_SIZE: usize = 66;
/// Bytes in a packed point.
pub const POINT_SIZE: usize = 66;
/// Bytes in a signature or a pre-signature.
pub const SIGNATURE_SIZE: usize = 132;
/// Bytes in a public nonce pair.
pub const PUB_NONCE_SIZE: usize = 132;

/// Why an operation failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// A point encoding is not a canonical packed point.
    InvalidPoint,
    /// A scalar encoding is not below the group order, or a secret is zero.
    InvalidScalar,
    /// A derived nonce, weight or point was zero or infinity.
    Degenerate,
    /// The roster has fewer than two keys or a duplicate.
    InvalidRoster,
    /// A signer index is out of range, or the key there is not the signer's.
    WrongSigner,
    /// The nonce list does not match the roster or the signer's own nonce.
    WrongNonces,
    /// The message differs from the one the nonce was bound to.
    WrongMessage,
    /// A partial signature or the final signature failed to verify.
    InvalidSignature,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self, f)
    }
}

impl std::error::Error for Error {}

// ---------------------------------------------------------------------------
// Hashing

fn frame(xof: &mut sha3::Shake256, data: &[u8]) {
    xof.update(&(data.len() as u64).to_be_bytes());
    xof.update(data);
}

/// `D(size, tag, parts...)`: SHAKE256 over
/// `F(profile) || F("SHAKE256") || F(tag) || U64(size) || F(part)...`,
/// where `F(x) = U64(len(x)) || x`.
pub fn expand(size: usize, tag: &str, parts: &[&[u8]]) -> Vec<u8> {
    let mut xof = sha3::Shake256::default();
    frame(&mut xof, PROFILE);
    frame(&mut xof, PRIMITIVE);
    frame(&mut xof, tag.as_bytes());
    xof.update(&(size as u64).to_be_bytes());
    for part in parts {
        frame(&mut xof, part);
    }
    let mut out = vec![0u8; size];
    xof.finalize_xof().read(&mut out);
    out
}

/// Reduces a 66-byte big-endian integer modulo the group order.
pub fn reduce(bytes: &[u8; SCALAR_SIZE]) -> Scalar {
    let mut wide = [0u8; 72];
    wide[6..].copy_from_slice(bytes);
    let n = NonZero::new(NistP521::ORDER).unwrap();
    let r = U576::from_be_slice(&wide).rem(&n);
    let mut repr = FieldBytes::default();
    repr.copy_from_slice(&r.to_be_bytes()[6..]);
    Scalar::from_repr(repr).unwrap()
}

/// `H(tag, parts...)`: `D(66, tag, parts...)` reduced modulo n.
pub fn hash_scalar(tag: &str, parts: &[&[u8]]) -> Scalar {
    let mut out = [0u8; SCALAR_SIZE];
    out.copy_from_slice(&expand(SCALAR_SIZE, tag, parts));
    reduce(&out)
}

// ---------------------------------------------------------------------------
// Encodings

/// `S(d)`: a scalar as 66 big-endian bytes.
pub fn encode_scalar(s: &Scalar) -> [u8; SCALAR_SIZE] {
    let mut out = [0u8; SCALAR_SIZE];
    out.copy_from_slice(&s.to_repr());
    out
}

/// Parses a canonical scalar: 66 big-endian bytes below n. Zero is allowed.
pub fn parse_scalar(bytes: &[u8; SCALAR_SIZE]) -> Result<Scalar, Error> {
    let mut repr = FieldBytes::default();
    repr.copy_from_slice(bytes);
    Option::from(Scalar::from_repr(repr)).ok_or(Error::InvalidScalar)
}

fn parse_secret(bytes: &[u8; SCALAR_SIZE]) -> Result<Scalar, Error> {
    let d = parse_scalar(bytes)?;
    if bool::from(d.is_zero()) {
        return Err(Error::InvalidScalar);
    }
    Ok(d)
}

/// `C(P)`: a finite point packed into 66 bytes, `BE(x + 2^527 (y mod 2))`.
/// Infinity has no encoding.
pub fn encode_point(p: &ProjectivePoint) -> Result<[u8; POINT_SIZE], Error> {
    if bool::from(p.is_identity()) {
        return Err(Error::Degenerate);
    }
    let sec = p.to_affine().to_encoded_point(true);
    let sec = sec.as_bytes();
    let mut out = [0u8; POINT_SIZE];
    out.copy_from_slice(&sec[1..]);
    out[0] |= (sec[0] & 1) << 7;
    Ok(out)
}

/// Parses a packed point. Clears only the parity bit; any other spare bit
/// set makes x too large, which the SEC1 decoder rejects.
pub fn parse_point(bytes: &[u8; POINT_SIZE]) -> Result<ProjectivePoint, Error> {
    let mut sec = [0u8; POINT_SIZE + 1];
    sec[0] = 2 + (bytes[0] >> 7);
    sec[1..].copy_from_slice(bytes);
    sec[1] &= 0x7f;
    let encoded = EncodedPoint::from_bytes(sec).map_err(|_| Error::InvalidPoint)?;
    let affine: Option<AffinePoint> = AffinePoint::from_encoded_point(&encoded).into();
    affine.map(ProjectivePoint::from).ok_or(Error::InvalidPoint)
}

/// The packed public key of a nonzero secret.
pub fn public_key(secret: &[u8; SCALAR_SIZE]) -> Result<[u8; POINT_SIZE], Error> {
    encode_point(&(ProjectivePoint::GENERATOR * parse_secret(secret)?))
}

fn signature(r: &[u8; POINT_SIZE], s: &Scalar) -> [u8; SIGNATURE_SIZE] {
    let mut sig = [0u8; SIGNATURE_SIZE];
    sig[..POINT_SIZE].copy_from_slice(r);
    sig[POINT_SIZE..].copy_from_slice(&encode_scalar(s));
    sig
}

fn split(sig: &[u8; SIGNATURE_SIZE]) -> ([u8; POINT_SIZE], [u8; SCALAR_SIZE]) {
    let mut r = [0u8; POINT_SIZE];
    let mut s = [0u8; SCALAR_SIZE];
    r.copy_from_slice(&sig[..POINT_SIZE]);
    s.copy_from_slice(&sig[POINT_SIZE..]);
    (r, s)
}

// ---------------------------------------------------------------------------
// Schnorr

fn challenge(r: &[u8; POINT_SIZE], pk: &[u8; POINT_SIZE], msg: &[u8]) -> Scalar {
    hash_scalar("schnorr/challenge", &[r, pk, msg])
}

/// `S(d) XOR D(66, "schnorr/aux", aux)`.
fn mask_secret(d: &Scalar, aux: &[u8; 32]) -> [u8; SCALAR_SIZE] {
    let mut masked = encode_scalar(d);
    for (m, a) in masked.iter_mut().zip(expand(SCALAR_SIZE, "schnorr/aux", &[aux])) {
        *m ^= a;
    }
    masked
}

/// Signs `msg` with `secret`, using 32 auxiliary bytes (zero by default in
/// libp521). Verifies the result before returning it.
pub fn sign(
    secret: &[u8; SCALAR_SIZE],
    msg: &[u8],
    aux: &[u8; 32],
) -> Result<[u8; SIGNATURE_SIZE], Error> {
    let mut d = parse_secret(secret)?;
    let pk = encode_point(&(ProjectivePoint::GENERATOR * d))?;
    let mut masked = mask_secret(&d, aux);
    let mut k = hash_scalar("schnorr/nonce", &[&masked, &pk, msg]);
    masked.zeroize();
    if bool::from(k.is_zero()) {
        d.zeroize();
        return Err(Error::Degenerate);
    }
    let r = encode_point(&(ProjectivePoint::GENERATOR * k))?;
    let s = k + challenge(&r, &pk, msg) * d;
    k.zeroize();
    d.zeroize();
    let sig = signature(&r, &s);
    if !verify(&pk, msg, &sig) {
        return Err(Error::InvalidSignature);
    }
    Ok(sig)
}

/// Verifies a signature: parses `R` and `s` canonically and checks that
/// `sG - eP` encodes to the supplied `R`.
pub fn verify(pk: &[u8; POINT_SIZE], msg: &[u8], sig: &[u8; SIGNATURE_SIZE]) -> bool {
    let (r, s) = split(sig);
    let (Ok(p), Ok(_), Ok(s)) = (parse_point(pk), parse_point(&r), parse_scalar(&s)) else {
        return false;
    };
    let q = ProjectivePoint::GENERATOR * s - p * challenge(&r, pk, msg);
    encode_point(&q).map(|got| got == r).unwrap_or(false)
}

// ---------------------------------------------------------------------------
// Adaptor signatures

/// Pre-signs `msg` under the adaptor point `adaptor`. The nonce derivation
/// binds `C(T)`, and the carried nonce is `R = kG + T`.
pub fn pre_sign(
    secret: &[u8; SCALAR_SIZE],
    msg: &[u8],
    aux: &[u8; 32],
    adaptor: &[u8; POINT_SIZE],
) -> Result<[u8; SIGNATURE_SIZE], Error> {
    let t = parse_point(adaptor)?;
    let mut d = parse_secret(secret)?;
    let pk = encode_point(&(ProjectivePoint::GENERATOR * d))?;
    let mut masked = mask_secret(&d, aux);
    let mut k = hash_scalar("schnorr/adaptor/nonce", &[&masked, &pk, adaptor, msg]);
    masked.zeroize();
    if bool::from(k.is_zero()) {
        d.zeroize();
        return Err(Error::Degenerate);
    }
    let r = encode_point(&(ProjectivePoint::GENERATOR * k + t))?;
    let s = k + challenge(&r, &pk, msg) * d;
    k.zeroize();
    d.zeroize();
    let pre = signature(&r, &s);
    if !pre_verify(&pk, msg, adaptor, &pre) {
        return Err(Error::InvalidSignature);
    }
    Ok(pre)
}

/// Checks `s'G - eP = R - T`, with `R - T` finite.
pub fn pre_verify(
    pk: &[u8; POINT_SIZE],
    msg: &[u8],
    adaptor: &[u8; POINT_SIZE],
    pre: &[u8; SIGNATURE_SIZE],
) -> bool {
    let (r_bytes, s) = split(pre);
    let (Ok(p), Ok(t), Ok(r), Ok(s)) = (
        parse_point(pk),
        parse_point(adaptor),
        parse_point(&r_bytes),
        parse_scalar(&s),
    ) else {
        return false;
    };
    let nonce = r - t;
    if bool::from(nonce.is_identity()) {
        return false;
    }
    ProjectivePoint::GENERATOR * s - p * challenge(&r_bytes, pk, msg) == nonce
}

/// Completes a pre-signature with the adaptor secret, without checking it.
pub fn adapt(
    pre: &[u8; SIGNATURE_SIZE],
    secret: &[u8; SCALAR_SIZE],
) -> Result<[u8; SIGNATURE_SIZE], Error> {
    let (r, s) = split(pre);
    let s = parse_scalar(&s)?;
    let t = parse_secret(secret)?;
    parse_point(&r)?;
    Ok(signature(&r, &(s + t)))
}

/// Completes a pre-signature after checking `tG = T`, `R != T`, and that
/// the completed signature verifies.
pub fn adapt_verified(
    pk: &[u8; POINT_SIZE],
    msg: &[u8],
    adaptor: &[u8; POINT_SIZE],
    pre: &[u8; SIGNATURE_SIZE],
    secret: &[u8; SCALAR_SIZE],
) -> Result<[u8; SIGNATURE_SIZE], Error> {
    if public_key(secret)? != *adaptor || pre[..POINT_SIZE] == adaptor[..] {
        return Err(Error::InvalidSignature);
    }
    let sig = adapt(pre, secret)?;
    if !verify(pk, msg, &sig) {
        return Err(Error::InvalidSignature);
    }
    Ok(sig)
}

/// Recovers the adaptor secret from a pre-signature and its completion,
/// which must carry the same `R`, and checks it against `adaptor`.
pub fn extract(
    pre: &[u8; SIGNATURE_SIZE],
    sig: &[u8; SIGNATURE_SIZE],
    adaptor: &[u8; POINT_SIZE],
) -> Result<[u8; SCALAR_SIZE], Error> {
    let (r, z) = split(pre);
    let (r2, s) = split(sig);
    parse_point(&r)?;
    if r != r2 {
        return Err(Error::InvalidSignature);
    }
    let t = parse_scalar(&s)? - parse_scalar(&z)?;
    let t_bytes = encode_scalar(&t);
    if public_key(&t_bytes)? != *adaptor {
        return Err(Error::InvalidSignature);
    }
    Ok(t_bytes)
}

// ---------------------------------------------------------------------------
// MuSig2: key aggregation and tweaks

/// The roster, its weights and the aggregate key, with any additive tweaks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeyAggContext {
    keys: Vec<[u8; POINT_SIZE]>,
    weights: Vec<Scalar>,
    list: [u8; 64],
    q: ProjectivePoint,
    tweak: Scalar,
}

/// Sorts packed keys lexicographically, as libp521's optional KeySort does.
pub fn sort_keys(keys: &mut [[u8; POINT_SIZE]]) {
    keys.sort();
}

impl KeyAggContext {
    /// Aggregates a roster of at least two distinct packed keys, in the
    /// order given. `L = D(64, "musig/list", C(P_1) || ... || C(P_u))` hashes
    /// the roster as one field. The key at index 1 has weight one; every
    /// other weight is `H("musig/weight", L, C(P_i))`.
    pub fn new(keys: Vec<[u8; POINT_SIZE]>) -> Result<Self, Error> {
        if keys.len() < 2 {
            return Err(Error::InvalidRoster);
        }
        for (i, key) in keys.iter().enumerate() {
            if keys[..i].contains(key) {
                return Err(Error::InvalidRoster);
            }
        }
        let roster: Vec<u8> = keys.concat();
        let mut list = [0u8; 64];
        list.copy_from_slice(&expand(64, "musig/list", &[&roster]));

        let mut weights = Vec::with_capacity(keys.len());
        let mut q = ProjectivePoint::IDENTITY;
        for (i, key) in keys.iter().enumerate() {
            let p = parse_point(key)?;
            let a = if i == 1 {
                Scalar::ONE
            } else {
                hash_scalar("musig/weight", &[&list, key])
            };
            if bool::from(a.is_zero()) {
                return Err(Error::Degenerate);
            }
            weights.push(a);
            q += p * a;
        }
        if bool::from(q.is_identity()) {
            return Err(Error::Degenerate);
        }
        Ok(KeyAggContext { keys, weights, list, q, tweak: Scalar::ZERO })
    }

    /// Adds `tG` to the aggregate key. `t` is a canonical 66-byte scalar;
    /// zero is valid. Fails if the key becomes infinity at this step.
    pub fn with_tweak(mut self, t: &[u8; SCALAR_SIZE]) -> Result<Self, Error> {
        let t = parse_scalar(t)?;
        self.q += ProjectivePoint::GENERATOR * t;
        if bool::from(self.q.is_identity()) {
            return Err(Error::Degenerate);
        }
        self.tweak += t;
        Ok(self)
    }

    /// The packed aggregate key, after tweaks.
    pub fn aggregated_key(&self) -> [u8; POINT_SIZE] {
        encode_point(&self.q).expect("aggregate key is finite")
    }

    /// The roster, in signing order.
    pub fn keys(&self) -> &[[u8; POINT_SIZE]] {
        &self.keys
    }
}

// ---------------------------------------------------------------------------
// MuSig2: nonces

/// A public nonce pair `C(U_i) || C(V_i)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PubNonce {
    /// `C(U_i)`.
    pub first: [u8; POINT_SIZE],
    /// `C(V_i)`.
    pub second: [u8; POINT_SIZE],
}

impl PubNonce {
    /// The 132-byte encoding.
    pub fn to_bytes(&self) -> [u8; PUB_NONCE_SIZE] {
        let mut out = [0u8; PUB_NONCE_SIZE];
        out[..POINT_SIZE].copy_from_slice(&self.first);
        out[POINT_SIZE..].copy_from_slice(&self.second);
        out
    }

    /// Parses a 132-byte pair, checking both points.
    pub fn from_bytes(bytes: &[u8; PUB_NONCE_SIZE]) -> Result<Self, Error> {
        let mut first = [0u8; POINT_SIZE];
        let mut second = [0u8; POINT_SIZE];
        first.copy_from_slice(&bytes[..POINT_SIZE]);
        second.copy_from_slice(&bytes[POINT_SIZE..]);
        parse_point(&first)?;
        parse_point(&second)?;
        Ok(PubNonce { first, second })
    }
}

/// When the message enters the session.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Binding {
    /// Known at nonce generation; signing must use the same message.
    Message(Vec<u8>),
    /// Supplied at signing.
    Deferred,
}

/// A secret nonce pair. Not `Clone`; consumed by signing; its scalars are
/// overwritten on drop.
pub struct SecNonce {
    k1: Scalar,
    k2: Scalar,
    pubkey: [u8; POINT_SIZE],
    public: PubNonce,
    binding: Binding,
}

impl Drop for SecNonce {
    fn drop(&mut self) {
        self.k1.zeroize();
        self.k2.zeroize();
    }
}

impl core::fmt::Debug for SecNonce {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SecNonce").field("public", &self.public).finish_non_exhaustive()
    }
}

fn nonce_pair(
    k1: Scalar,
    k2: Scalar,
    pubkey: [u8; POINT_SIZE],
    binding: Binding,
) -> Result<SecNonce, Error> {
    let mut nonce = SecNonce {
        k1,
        k2,
        pubkey,
        public: PubNonce { first: [0; POINT_SIZE], second: [0; POINT_SIZE] },
        binding,
    };
    if bool::from(k1.is_zero()) || bool::from(k2.is_zero()) {
        return Err(Error::Degenerate);
    }
    nonce.public = PubNonce {
        first: encode_point(&(ProjectivePoint::GENERATOR * k1))?,
        second: encode_point(&(ProjectivePoint::GENERATOR * k2))?,
    };
    Ok(nonce)
}

impl SecNonce {
    /// NonceGen with a known roster. `fresh` must be 32 fresh, unpredictable
    /// bytes. The fields are `fresh, S(d_i), C(P_i), L, C(Q)`, with the
    /// message appended when it is known (`musig/nonce1`, `musig/nonce2`);
    /// without it the tags are `musig/pre/nonce1` and `musig/pre/nonce2`
    /// and the message is supplied at signing. `Q` is the tweaked key.
    pub fn generate(
        ctx: &KeyAggContext,
        signer_index: usize,
        secret: &[u8; SCALAR_SIZE],
        fresh: &[u8; 32],
        message: Option<&[u8]>,
    ) -> Result<SecNonce, Error> {
        let pk = public_key(secret)?;
        if ctx.keys.get(signer_index) != Some(&pk) {
            return Err(Error::WrongSigner);
        }
        let q = ctx.aggregated_key();
        let mut fields: Vec<&[u8]> = vec![fresh, secret, &pk, &ctx.list, &q];
        let (tag1, tag2, binding) = match message {
            Some(m) => {
                fields.push(m);
                ("musig/nonce1", "musig/nonce2", Binding::Message(m.to_vec()))
            }
            None => ("musig/pre/nonce1", "musig/pre/nonce2", Binding::Deferred),
        };
        let k1 = hash_scalar(tag1, &fields);
        let k2 = hash_scalar(tag2, &fields);
        nonce_pair(k1, k2, pk, binding)
    }

    /// Reserves a nonce pair before the roster, tweaks or message are known
    /// (`musig/early/nonce1`, `musig/early/nonce2` over `fresh, S(d_i),
    /// C(P_i)`). The message is supplied at signing. The signers must still
    /// authenticate the roster and agree on the key before signing.
    pub fn reserve(secret: &[u8; SCALAR_SIZE], fresh: &[u8; 32]) -> Result<SecNonce, Error> {
        let pk = public_key(secret)?;
        let k1 = hash_scalar("musig/early/nonce1", &[fresh, secret, &pk]);
        let k2 = hash_scalar("musig/early/nonce2", &[fresh, secret, &pk]);
        nonce_pair(k1, k2, pk, Binding::Deferred)
    }

    /// The public nonce pair to send to the other signers.
    pub fn public_nonce(&self) -> PubNonce {
        self.public
    }
}

// ---------------------------------------------------------------------------
// MuSig2: signing

struct Round {
    b: Scalar,
    e: Scalar,
    r: [u8; POINT_SIZE],
}

fn session(ctx: &KeyAggContext, nonces: &[PubNonce], msg: &[u8]) -> Result<Round, Error> {
    if nonces.len() != ctx.keys.len() {
        return Err(Error::WrongNonces);
    }
    let (mut u, mut v) = (ProjectivePoint::IDENTITY, ProjectivePoint::IDENTITY);
    for n in nonces {
        u += parse_point(&n.first)?;
        v += parse_point(&n.second)?;
    }
    let (u_bytes, v_bytes) = (encode_point(&u)?, encode_point(&v)?);
    let q = ctx.aggregated_key();
    let b = hash_scalar("musig/binding", &[&u_bytes, &v_bytes, &q, msg]);
    let r = encode_point(&(u + v * b))?;
    let e = challenge(&r, &q, msg);
    Ok(Round { b, e, r })
}

fn check_partial(
    ctx: &KeyAggContext,
    i: usize,
    nonce: &PubNonce,
    z: &Scalar,
    t: &Round,
) -> Result<bool, Error> {
    let p = parse_point(&ctx.keys[i])?;
    let r = parse_point(&nonce.first)? + parse_point(&nonce.second)? * t.b;
    Ok(ProjectivePoint::GENERATOR * z == r + p * (t.e * ctx.weights[i]))
}

/// Produces signer `signer_index`'s partial signature, consuming its secret
/// nonce. `nonces` holds every signer's public pair in roster order,
/// including the signer's own. The share is checked before it is returned.
pub fn sign_partial(
    ctx: &KeyAggContext,
    signer_index: usize,
    secret: &[u8; SCALAR_SIZE],
    secnonce: SecNonce,
    nonces: &[PubNonce],
    msg: &[u8],
) -> Result<[u8; SCALAR_SIZE], Error> {
    let mut d = parse_secret(secret)?;
    if ctx.keys.get(signer_index) != Some(&secnonce.pubkey)
        || encode_point(&(ProjectivePoint::GENERATOR * d))? != secnonce.pubkey
    {
        d.zeroize();
        return Err(Error::WrongSigner);
    }
    if nonces.len() != ctx.keys.len() || nonces[signer_index] != secnonce.public {
        d.zeroize();
        return Err(Error::WrongNonces);
    }
    if let Binding::Message(m) = &secnonce.binding {
        if m.as_slice() != msg {
            d.zeroize();
            return Err(Error::WrongMessage);
        }
    }
    let t = session(ctx, nonces, msg)?;
    let z = secnonce.k1 + t.b * secnonce.k2 + t.e * ctx.weights[signer_index] * d;
    d.zeroize();
    drop(secnonce);
    if !check_partial(ctx, signer_index, &nonces[signer_index], &z, &t)? {
        return Err(Error::InvalidSignature);
    }
    Ok(encode_scalar(&z))
}

/// Verifies signer `signer_index`'s partial signature against its public
/// nonce: `s_i G = U_i + b V_i + e a_i P_i`.
pub fn verify_partial(
    ctx: &KeyAggContext,
    signer_index: usize,
    nonces: &[PubNonce],
    msg: &[u8],
    share: &[u8; SCALAR_SIZE],
) -> bool {
    if signer_index >= ctx.keys.len() {
        return false;
    }
    let (Ok(t), Ok(z)) = (session(ctx, nonces, msg), parse_scalar(share)) else {
        return false;
    };
    check_partial(ctx, signer_index, &nonces[signer_index], &z, &t).unwrap_or(false)
}

/// Verifies every share, sums them, adds `eT` once for the tweaks, and
/// verifies `C(R) || S(s)` under the aggregate key before returning it.
pub fn aggregate(
    ctx: &KeyAggContext,
    nonces: &[PubNonce],
    shares: &[[u8; SCALAR_SIZE]],
    msg: &[u8],
) -> Result<[u8; SIGNATURE_SIZE], Error> {
    let t = session(ctx, nonces, msg)?;
    if shares.len() != ctx.keys.len() {
        return Err(Error::WrongNonces);
    }
    let mut s = Scalar::ZERO;
    for (i, share) in shares.iter().enumerate() {
        let z = parse_scalar(share)?;
        if !check_partial(ctx, i, &nonces[i], &z, &t)? {
            return Err(Error::InvalidSignature);
        }
        s += z;
    }
    s += t.e * ctx.tweak;
    let sig = signature(&t.r, &s);
    if !verify(&ctx.aggregated_key(), msg, &sig) {
        return Err(Error::InvalidSignature);
    }
    Ok(sig)
}
