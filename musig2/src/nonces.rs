use crate::errors::DecodeError;
use crate::{BinaryEncoding, Keypair};

use secp::{MaybePoint, MaybeScalar, Point, Scalar, G};

/// The size of a serialized [`SecNonce`] in bytes.
pub const SEC_NONCE_SIZE: usize = crate::widths::SEC_NONCE;

/// The size of a serialized [`PubNonce`] in bytes.
pub const PUB_NONCE_SIZE: usize = crate::widths::PUB_NONCE;

/// Represents the primary source of entropy for building a [`SecNonce`].
///
/// Often referred to as the variable `rand` in
/// [BIP-0327](https://github.com/bitcoin/bips/blob/master/bip-0327.mediawiki) and
/// [BIP-0340](https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki)
pub struct NonceSeed(pub [u8; crate::widths::NONCE_SEED]);

impl From<[u8; crate::widths::NONCE_SEED]> for NonceSeed {
    /// Converts a byte array to a `NonceSeed` by moving.
    fn from(bytes: [u8; crate::widths::NONCE_SEED]) -> Self {
        NonceSeed(bytes)
    }
}

impl From<&[u8; crate::widths::NONCE_SEED]> for NonceSeed {
    /// Converts a reference to a byte array to a `NonceSeed` by copying.
    fn from(bytes: &[u8; crate::widths::NONCE_SEED]) -> Self {
        NonceSeed(*bytes)
    }
}

#[cfg(any(test, feature = "rand"))]
impl<T: rand::RngCore + rand::CryptoRng> From<&mut T> for NonceSeed {
    /// This implementation draws a [`NonceSeed`] from a mutable reference
    /// to a CSPRNG. Panics if the RNG fails to fill the seed with
    /// `widths::SCALAR` random bytes.
    fn from(rng: &mut T) -> NonceSeed {
        let mut bytes = [0u8; crate::widths::NONCE_SEED];
        rng.try_fill_bytes(&mut bytes)
            .expect("error generating secure secret nonce seed");
        NonceSeed(bytes)
    }
}

/// XOR two byte slices of equal length.
///
/// Fork addition. The array form above cannot take a hash output whose width
/// is known only at runtime, which is what a variable-width hasher produces.
pub(crate) fn xor_slices(a: &[u8], b: &[u8]) -> Vec<u8> {
    assert_eq!(a.len(), b.len(), "xor_slices: length mismatch");
    a.iter().zip(b.iter()).map(|(x, y)| x ^ y).collect()
}

fn extra_input_length_check<T: AsRef<[u8]>>(extra_inputs: &[T]) {
    let total_len: usize = extra_inputs
        .iter()
        .map(|extra_input| extra_input.as_ref().len())
        .sum();
    assert!(
        total_len <= u32::MAX as usize,
        "excessive use of extra_input when building secnonce; max length is 2^32 bytes"
    );
}

/// A set of optional parameters which can be provided to _spice up_ the
/// entropy of the secret nonces generated for a signing session.
/// These parameters are usually not functionally required for any operations
/// after nonce generation.
///
/// This type is meant to be used as a parameter of the state-machine API available
/// via [`FirstRound`][crate::FirstRound] and [`SecondRound`][crate::SecondRound].
/// For standalone nonce generation, see [`SecNonceBuilder`] or [`SecNonce::generate`].
///
/// If you do not use the state-machine API, beware that if you provide a secret key
/// in the `SecNonceSpices` and then pass the spices to [`SecNonceBuilder::with_spices`],
/// it will override any public or secret key given explicitly in the constructors
/// of [`SecNonceBuilder`].
#[derive(Clone, Default)]
pub struct SecNonceSpices<'ns> {
    pub(crate) seckey: Option<Keypair>,
    pub(crate) message: Option<&'ns dyn AsRef<[u8]>>,
    pub(crate) extra_inputs: Vec<&'ns dyn AsRef<[u8]>>,
}

impl<'ns> SecNonceSpices<'ns> {
    /// Creates a new empty set of `SecNonceSpices`. Same as [`SecNonceSpices::default`].
    pub fn new() -> SecNonceSpices<'ns> {
        SecNonceSpices::default()
    }

    /// Add the secret key you intend to sign with to the spice rack.
    /// This must be the secret key which will be used to sign with,
    /// otherwise a validation error will occur later.
    pub fn with_seckey(self, seckey: impl Into<Keypair>) -> SecNonceSpices<'ns> {
        SecNonceSpices {
            seckey: Some(seckey.into()),
            ..self
        }
    }

    /// Spices up the nonce with the message you intend to sign. This doesn't
    /// need to be the actual message you end up signing, but consistency would help.
    pub fn with_message<M: AsRef<[u8]>>(self, message: &'ns M) -> SecNonceSpices<'ns> {
        SecNonceSpices {
            message: Some(message),
            ..self
        }
    }

    /// Add some arbitrary extra input, any context-specific data you have on hand, to
    /// spice up the nonce generation process. This method is additive, appending
    /// further extra data on top of previous chunks, which will all be cumulatively
    /// hashed to produce the final secret nonce. Extra input accumulate in memory
    /// up to a limit of [`u32::MAX`] bytes (about 4GB). This method will panic if
    /// the sum of all extra inputs attached to the spice rack would exceed that limit.
    ///
    /// ```
    /// let session_id = [0x11u8; 16];
    ///
    /// musig2::SecNonceSpices::new()
    ///     .with_extra_input(b"hello world")
    ///     .with_extra_input(&session_id)
    ///     .with_extra_input(&(42u32).to_be_bytes());
    /// ```
    pub fn with_extra_input<E: AsRef<[u8]>>(mut self, extra_input: &'ns E) -> SecNonceSpices<'ns> {
        self.extra_inputs.push(extra_input);
        extra_input_length_check(&self.extra_inputs);
        self
    }
}

/// A helper struct used to construct [`SecNonce`] instances.
///
/// `SecNonceBuilder` allows piecemeal salting of the resulting `SecNonce`
/// depending on what is available to the caller.
///
/// `SecNonce`s can be constructed in a variety of ways using different
/// input sources to increase their entropy. While simple random sampling
/// of `SecNonce` is acceptable in theory, RNGs can fail quietly sometimes.
/// If possible, it is highly recommended to also salt the nonce with
/// session-specific data, such as the message being signed, or the
/// public/secret key which will be used for signing.
///
/// At bare minimum, [`SecNonceBuilder::from_pubkey`] requires 32 random input bytes
/// and the public key which will be used for signing. Chainable methods
/// can be used thereafter to salt the resulting nonce with additional data. The
/// nonce can be finalized and returned by [`SecNonceBuilder::build`].
///
/// # Example
///
/// Here we construct a nonce which we intend to use to sign the byte string
/// `b"hello world"` with a specific public key.
///
/// On P-521, libp521 derives nonces from the secret key, so use
/// [`SecNonceBuilder::from_seckey`] there.
///
pub struct SecNonceBuilder<'snb> {
    nonce_seed_bytes: [u8; crate::widths::NONCE_SEED],
    seckey: Option<Scalar>,
    pubkey: Point,
    aggregated_pubkey: Option<Point>,
    message: Option<&'snb [u8]>,
    extra_inputs: Vec<&'snb dyn AsRef<[u8]>>,
    key_list: Option<Vec<u8>>,
}

impl<'snb> SecNonceBuilder<'snb> {
    /// Start building a nonce, seeded with the given random data
    /// source `nonce_seed` and the participant's `pubkey`.
    ///
    /// The `nonce_seed` should be either:
    ///
    /// - 32 bytes drawn from a cryptographically secure RNG, OR
    /// - a mutable reference to a secure RNG.
    ///
    ///
    /// The returned `SecNonce` is bound to the given `pubkey`. Signing with
    /// a secret key that does not correspond to this public key will fail with
    /// [`SigningError::SecNoncePubkeyMismatch`][crate::errors::SigningError::SecNoncePubkeyMismatch].
    ///
    /// # WARNING
    ///
    /// It is critical for the `nonce_seed` to be **sampled randomly,** and NOT
    /// constructed deterministically based on signing session data. Otherwise,
    /// the signer can be [tricked into reusing the same nonce for concurrent
    /// signing sessions, thus exposing their secret key.](
    #[doc = "https://medium.com/blockstream/musig-dn-schnorr-multisignatures\
             -with-verifiably-deterministic-nonces-27424b5df9d6#e3b6)"]
    pub fn from_pubkey(
        nonce_seed: impl Into<NonceSeed>,
        pubkey: impl Into<Point>,
    ) -> SecNonceBuilder<'snb> {
        let NonceSeed(nonce_seed_bytes) = nonce_seed.into();
        SecNonceBuilder {
            nonce_seed_bytes,
            pubkey: pubkey.into(),
            seckey: None,
            aggregated_pubkey: None,
            message: None,
            extra_inputs: Vec::new(),
            key_list: None,
        }
    }

    /// Start building a nonce, seeded with the given random data
    /// source `nonce_seed` and the participant's secret key `seckey`.
    ///
    /// The `nonce_seed` should be either:
    ///
    /// - 32 bytes drawn from a cryptographically secure RNG, OR
    /// - a mutable reference to a secure RNG.
    ///
    /// ```
    /// use rand::RngCore as _;
    /// use secp::Scalar;
    ///
    /// let seckey = Scalar::two();
    ///
    /// #[cfg(feature = "rand")]
    /// // Sample the seed automatically
    /// let secnonce = musig2::SecNonceBuilder::from_seckey(&mut rand::rngs::OsRng, seckey)
    ///     .with_message(b"hello world!")
    ///     .build();
    ///
    /// // Sample the seed manually
    /// let mut nonce_seed = [0u8; musig2::widths::NONCE_SEED];
    /// rand::rngs::OsRng.fill_bytes(&mut nonce_seed);
    /// let secnonce = musig2::SecNonceBuilder::from_seckey(nonce_seed, seckey)
    ///     .with_message(b"hello world!")
    ///     .build();
    /// ```
    ///
    /// The returned `SecNonce` is bound to the given `seckey`. Signing with
    /// a different secret key will fail with
    /// [`SigningError::SecNoncePubkeyMismatch`][crate::errors::SigningError::SecNoncePubkeyMismatch].
    ///
    /// # WARNING
    ///
    /// It is critical for the `nonce_seed` to be **sampled randomly,** and NOT
    /// constructed deterministically based on signing session data. Otherwise,
    /// the signer can be [tricked into reusing the same nonce for concurrent
    /// signing sessions, thus exposing their secret key.](
    #[doc = "https://medium.com/blockstream/musig-dn-schnorr-multisignatures\
             -with-verifiably-deterministic-nonces-27424b5df9d6#e3b6)"]
    pub fn from_seckey(
        nonce_seed: impl Into<NonceSeed>,
        seckey: impl Into<Keypair>,
    ) -> SecNonceBuilder<'snb> {
        let NonceSeed(nonce_seed_bytes) = nonce_seed.into();
        let keypair: Keypair = seckey.into();
        SecNonceBuilder {
            nonce_seed_bytes,
            pubkey: keypair.pubkey(),
            seckey: Some(keypair.seckey()),
            aggregated_pubkey: None,
            message: None,
            extra_inputs: Vec::new(),
            key_list: None,
        }
    }

    /// Salt the resulting nonce with the message which we expect to be signing with
    /// the nonce. With [`with_key_agg_ctx`][Self::with_key_agg_ctx] the
    /// message is a field of libp521's NonceGen; without it, the message is
    /// hashed into the fresh randomness, so it always changes the nonce.
    pub fn with_message<M: AsRef<[u8]>>(self, msg: &'snb M) -> SecNonceBuilder<'snb> {
        SecNonceBuilder {
            message: Some(msg.as_ref()),
            ..self
        }
    }

    /// Salt the resulting nonce with the aggregated public key which we expect to aggregate
    /// signatures for.
    pub fn with_aggregated_pubkey(
        self,
        aggregated_pubkey: impl Into<Point>,
    ) -> SecNonceBuilder<'snb> {
        SecNonceBuilder {
            aggregated_pubkey: Some(aggregated_pubkey.into()),
            ..self
        }
    }

    /// Binds the nonce to a signing session: the aggregated key, and on
    /// P-521 also the roster digest `L`, which libp521's known-roster
    /// NonceGen hashes. Prefer this to
    /// [`with_aggregated_pubkey`][Self::with_aggregated_pubkey] when the
    /// context is at hand.
    pub fn with_key_agg_ctx(self, key_agg_ctx: &crate::KeyAggContext) -> SecNonceBuilder<'snb> {
        SecNonceBuilder {
            aggregated_pubkey: Some(key_agg_ctx.aggregated_pubkey()),
            key_list: Some(key_agg_ctx.key_list_hash()),
            ..self
        }
    }

    /// Salt the resulting nonce with arbitrary extra input bytes. This might be context-specific
    /// data like a signing session ID, the name of the protocol, the current timestamp, whatever
    /// you want, really.
    ///
    /// This method is additive; it does not overwrite the `extra_input` values added by previous
    /// invocations of itself. This allows the caller to salt the nonce with an arbitrary amount
    /// of extra entropy as desired, up to a limit of [`u32::MAX`] bytes (about 4GB). This method
    /// will panic if the sum of all extra inputs attached to the builder would exceed that limit.
    ///
    /// ```
    /// # let nonce_seed = [0xABu8; musig2::widths::NONCE_SEED];
    /// # let seckey = secp::Scalar::two();
    /// let remote_ip = [127u8, 0, 0, 1];
    ///
    /// let secnonce = musig2::SecNonceBuilder::from_seckey(nonce_seed, seckey)
    ///     .with_extra_input(b"MyApp")
    ///     .with_extra_input(&remote_ip)
    ///     .with_extra_input(&String::from("What's up buttercup?"))
    ///     .build();
    /// ```
    pub fn with_extra_input<E: AsRef<[u8]>>(
        mut self,
        extra_input: &'snb E,
    ) -> SecNonceBuilder<'snb> {
        self.extra_inputs.push(extra_input);
        extra_input_length_check(&self.extra_inputs);
        self
    }

    /// Sprinkles in a set of [`SecNonceSpices`] to this nonce builder. Extra inputs in
    /// `spices` are appended to the builder (see [`SecNonceBuilder::with_extra_input`]).
    /// The secret key and message will be merged with those in `spices`, preferring
    /// parameters in `spices` if they are present. If a secret key is present in
    /// `spices`, it will also derive the signing public key and override the public
    /// key given in [`SecNonceBuilder::from_pubkey`] or derived in [`SecNonceBuilder::from_seckey`].
    pub fn with_spices(mut self, spices: SecNonceSpices<'snb>) -> SecNonceBuilder<'snb> {
        if let Some(keypair) = spices.seckey {
            self.seckey = Some(keypair.seckey());
            self.pubkey = keypair.pubkey();
        }

        self.message = spices.message.map(|msg| msg.as_ref()).or(self.message);

        let mut new_extra_inputs = spices.extra_inputs;
        self.extra_inputs.append(&mut new_extra_inputs);
        extra_input_length_check(&self.extra_inputs);

        self
    }

    /// Build the secret nonce by hashing all of the builder's inputs into two
    /// byte arrays, and reducing those byte arrays modulo the curve order into
    /// two scalars `k1` and `k2`. These scalars and the signing public key form
    /// the `SecNonce`.
    ///
    /// If the reduction results in an output of zero for either scalar,
    /// we use a nonce of 1 instead for that scalar.
    ///
    /// This method matches the standard nonce generation algorithm specified in
    /// [BIP327](https://github.com/bitcoin/bips/blob/master/bip-0327.mediawiki),
    /// except in the extremely unlikely case of a hash reducing to zero.
    pub fn build(self) -> SecNonce {
        return self.build_libp521();
    }

    /// libp521 draft 4 NonceGen. The mode follows from what was supplied:
    ///
    /// - with [`with_key_agg_ctx`][Self::with_key_agg_ctx], the known-roster
    ///   mode over `fresh, S(d), C(P), L, C(Q)`, with the message appended
    ///   and tags `musig/nonce1`/`musig/nonce2` if a message was given, or
    ///   tags `musig/pre/nonce1`/`musig/pre/nonce2` if not;
    /// - otherwise early reservation, over `fresh, S(d), C(P)` with tags
    ///   `musig/early/nonce1`/`musig/early/nonce2`. An aggregated key or a
    ///   message given without the roster is salted into `fresh` (see below).
    ///
    /// libp521's NonceGen has no slot for extra inputs, or for an aggregated
    /// key or a message given without the roster. So that they still
    /// separate sessions, as they do under BIP-327, they are hashed into
    /// `fresh`:
    ///
    /// - without a message,
    ///   `fresh = D(32, "pqmusig2/nonce/salt", seed, [C(Q)], extra...)`,
    ///   with `C(Q)` only for a lone aggregated key;
    /// - with a message and no roster,
    ///   `fresh = D(32, "pqmusig2/nonce/salt/message", seed, C(Q), m, extra...)`,
    ///   where the `C(Q)` field is empty if no aggregated key was given.
    ///
    /// With none of these, `fresh` is the seed itself, as libp521 specifies.
    ///
    /// # Panics
    ///
    /// If no secret key was given: libp521 derives nonces from `S(d)`. Use
    /// [`from_seckey`][Self::from_seckey] or spices with a secret key.

    fn build_libp521(self) -> SecNonce {
        use crate::ciphersuite::TaggedHash;
        let seckey = self
            .seckey
            .expect("P-521 (libp521) nonce generation needs the signer's secret key");
        let secret = zeroize::Zeroizing::new(seckey.serialize());
        let pubkey = self.pubkey.serialize();
        let aggregated = self.aggregated_pubkey.map(|q| q.serialize());

        let lone_aggregated = match (&self.key_list, &aggregated) {
            (None, Some(q)) => Some(q),
            _ => None,
        };
        // Only the known-roster mode hashes the message itself.
        let unbound_message = match self.key_list {
            None => self.message,
            Some(_) => None,
        };
        let fresh = if lone_aggregated.is_none()
            && unbound_message.is_none()
            && self.extra_inputs.is_empty()
        {
            zeroize::Zeroizing::new(self.nonce_seed_bytes)
        } else {
            let mut h = match unbound_message {
                None => {
                    let mut h = TaggedHash::new(b"pqmusig2/nonce/salt");
                    h.update(&self.nonce_seed_bytes);
                    if let Some(q) = lone_aggregated {
                        h.update(q);
                    }
                    h
                }
                // Its own tag, and a `C(Q)` field that is empty when there
                // is no key, so the message cannot be read as an extra input.
                Some(message) => {
                    let mut h = TaggedHash::new(b"pqmusig2/nonce/salt/message");
                    h.update(&self.nonce_seed_bytes);
                    h.update(lone_aggregated.map_or(&[][..], |q| &q[..]));
                    h.update(message);
                    h
                }
            };
            for extra in &self.extra_inputs {
                h.update(extra.as_ref());
            }
            let mut salted = [0u8; crate::widths::NONCE_SEED];
            salted.copy_from_slice(&h.to_vec(crate::widths::NONCE_SEED));
            zeroize::Zeroizing::new(salted)
        };

        let mut fields: Vec<&[u8]> = vec![&fresh[..], &secret[..], &pubkey];
        let tags: (&'static [u8], &'static [u8]) = match (&self.key_list, &aggregated) {
            (Some(list), Some(q)) => {
                fields.push(list);
                fields.push(q);
                match self.message {
                    Some(m) => {
                        fields.push(m);
                        (b"musig/nonce1", b"musig/nonce2")
                    }
                    None => (b"musig/pre/nonce1", b"musig/pre/nonce2"),
                }
            }
            _ => (b"musig/early/nonce1", b"musig/early/nonce2"),
        };
        let draw = |tag: &'static [u8]| {
            let mut h = TaggedHash::new(tag);
            for field in &fields {
                h.update(field);
            }
            // libp521 rejects a zero nonce; it occurs with probability 2^-521.
            match h.to_scalar() {
                MaybeScalar::Zero => Scalar::one(),
                MaybeScalar::Valid(k) => k,
            }
        };
        SecNonce {
            k1: draw(tags.0),
            k2: draw(tags.1),
            pubkey: self.pubkey,
        }
    }
}

/// A pair of secret nonce scalars and a pubkey, used to conceal a secret key when
/// co-signing a message.
///
/// The secret nonce provides randomness, blinding a signer's private key when
/// signing. It is imperative that the same `SecNonce` is not used to sign more
/// than one message with the same key, as this would allow an observer to
/// compute the private key used to create both signatures.
///
/// `SecNonce`s can be constructed in a variety of ways using different
/// input sources to increase their entropy. See [`SecNonceBuilder`] and
/// [`SecNonce::build_with_pubkey`] to explore secure nonce generation using
/// contextual entropy sources.
///
/// Ideally, `SecNonce`s should be generated with a cryptographically secure
/// random number generator via [`SecNonce::generate`].
///
/// A `SecNonce` can be serialized with the [`SecNonce::serialize`] method. The
/// serialized format matches the 97-byte encoding of BIP-327, which embeds the
/// signing public key alongside the two secret nonce scalars, so signing can
/// reject incorrect secret keys.
///
/// `SecNonce` is not `Clone`: a secret nonce must be used at most once, and
/// signing consumes it. Its scalars are overwritten when it is dropped.
/// `Scalar` is `Copy`, so this clears only the `SecNonce` itself, not copies
/// a caller made of its fields or of its serialized bytes.
///
/// ```compile_fail
/// fn needs_clone<T: Clone>() {}
/// needs_clone::<musig2::SecNonce>();
/// ```
#[derive(Debug, Eq, PartialEq)]
pub struct SecNonce {
    pub(crate) k1: Scalar,
    pub(crate) k2: Scalar,
    pub(crate) pubkey: Point,
}

impl zeroize::Zeroize for SecNonce {
    fn zeroize(&mut self) {
        // A `Scalar` cannot be zero, so overwrite each with one. Volatile
        // writes and the fence keep the compiler from eliding the stores.
        unsafe {
            core::ptr::write_volatile(&mut self.k1, Scalar::one());
            core::ptr::write_volatile(&mut self.k2, Scalar::one());
        }
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }
}

impl Drop for SecNonce {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(self);
    }
}

impl zeroize::ZeroizeOnDrop for SecNonce {}

#[cfg(test)]
impl SecNonce {
    /// Test-only copy, so a test can sign twice with one nonce to check
    /// rejection paths. Production code cannot duplicate a `SecNonce`.
    pub(crate) fn duplicate(&self) -> SecNonce {
        SecNonce {
            k1: self.k1,
            k2: self.k2,
            pubkey: self.pubkey,
        }
    }
}

impl SecNonce {
    /// Construct a new `SecNonce` from the given individual nonce values and
    /// the public key it is bound to.
    pub fn new<T: Into<Scalar>>(k1: T, k2: T, pubkey: impl Into<Point>) -> SecNonce {
        SecNonce {
            k1: k1.into(),
            k2: k2.into(),
            pubkey: pubkey.into(),
        }
    }

    /// Constructs a new [`SecNonceBuilder`] from the given nonce seed and public key.
    ///
    /// See [`SecNonceBuilder::from_pubkey`].
    pub fn build_with_pubkey<'snb>(
        nonce_seed: impl Into<NonceSeed>,
        pubkey: impl Into<Point>,
    ) -> SecNonceBuilder<'snb> {
        SecNonceBuilder::from_pubkey(nonce_seed, pubkey)
    }

    /// Constructs a new [`SecNonceBuilder`] from the given nonce seed and secret key.
    ///
    /// See [`SecNonceBuilder::from_seckey`].
    pub fn build_with_seckey<'snb>(
        nonce_seed: impl Into<NonceSeed>,
        seckey: impl Into<Keypair>,
    ) -> SecNonceBuilder<'snb> {
        SecNonceBuilder::from_seckey(nonce_seed, seckey)
    }

    /// Generates a `SecNonce` securely from the given input arguments.
    ///
    /// - `nonce_seed`: the primary source of entropy used to generate the nonce.
    ///   Can be any type that converts to [`NonceSeed`], such as
    ///   [`&mut rand::rngs::OsRng`][rand::rngs::OsRng] or `[u8; 32]`.
    /// - `seckey`: the secret key which will be used to sign the message.
    /// - `aggregated_pubkey`: the aggregated public key.
    /// - `message`: the message which will be signed.
    /// - `extra_input`: arbitrary context data used to increase the entropy
    ///   of the resulting nonces.
    ///
    /// This implementation matches the specfication of nonce generation in BIP327,
    /// and all arguments are required. If you cannot supply all arguments
    /// to the nonce generation algorithm, use [`SecNonceBuilder`].
    ///
    /// The returned `SecNonce` is bound to the given `seckey`. Signing with
    /// a different secret key will fail with
    /// [`SigningError::SecNoncePubkeyMismatch`][crate::errors::SigningError::SecNoncePubkeyMismatch].
    ///
    /// Panics if the extra input length is greater than [`u32::MAX`].
    pub fn generate(
        nonce_seed: impl Into<NonceSeed>,
        seckey: impl Into<Keypair>,
        aggregated_pubkey: impl Into<Point>,
        message: impl AsRef<[u8]>,
        extra_input: impl AsRef<[u8]>,
    ) -> SecNonce {
        Self::build_with_seckey(nonce_seed, seckey)
            .with_aggregated_pubkey(aggregated_pubkey)
            .with_message(&message)
            .with_extra_input(&extra_input)
            .build()
    }

    /// Samples a random pair of secret nonces directly from a CSPRNG.
    ///
    /// Whenever possible, we recommended to use [`SecNonce::generate`] or
    /// [`SecNonceBuilder`] instead of this method. If the RNG fails silently for
    /// any reason, it may result in duplicate `SecNonce` values, which will lead
    /// to private key exposure if this same nonce is used in more than one signing
    /// session.
    ///
    /// [`SecNonce::generate`] is more secure because it combines multiple sources of
    /// entropy to compute the final nonce.
    ///
    /// The returned `SecNonce` is bound to the given `pubkey`. Signing with
    /// a secret key that does not correspond to this public key will fail with
    /// [`SigningError::SecNoncePubkeyMismatch`][crate::errors::SigningError::SecNoncePubkeyMismatch].
    #[cfg(any(test, feature = "rand"))]
    pub fn random<R>(rng: &mut R, pubkey: impl Into<Point>) -> SecNonce
    where
        R: rand::RngCore + rand::CryptoRng,
    {
        SecNonce {
            k1: Scalar::random(rng),
            k2: Scalar::random(rng),
            pubkey: pubkey.into(),
        }
    }

    /// Returns the corresponding public nonce for this secret nonce. The public nonce
    /// is safe to share with other signers.
    pub fn public_nonce(&self) -> PubNonce {
        PubNonce {
            R1: self.k1 * G,
            R2: self.k2 * G,
        }
    }
}

/// Represents a public nonce derived from a secret nonce. It is composed
/// of two public points, `R1` and `R2`, derived by base-point multiplying
/// the two scalars in a `SecNonce`.
///
/// `PubNonce` can be derived from a [`SecNonce`] using [`SecNonce::public_nonce`],
/// or it can be constructed manually with [`PubNonce::new`].
#[derive(Debug, Eq, PartialEq, Clone, Hash, Ord, PartialOrd)]
pub struct PubNonce {
    #[allow(missing_docs)]
    pub R1: Point,
    #[allow(missing_docs)]
    pub R2: Point,
}

impl PubNonce {
    /// Construct a new `PubNonce` from the given pair of public nonce points.
    pub fn new<T: Into<Point>>(R1: T, R2: T) -> PubNonce {
        PubNonce {
            R1: R1.into(),
            R2: R2.into(),
        }
    }
}

/// Represents a aggregate sum of public nonces derived from secret nonces.
///
/// `AggNonce` can be created by summing a collection of `PubNonce` points
/// by using [`AggNonce::sum`] or by making use of the
/// [`std::iter::Sum`](#impl-Sum<P>-for-AggNonce) implementation. An aggregated
/// nonce can also be constructed directly by using [`AggNonce::new`].
///
/// An aggregated nonce's points are allowed to be infinity (AKA the zero point).
/// If this occurs, then likely at least one signer is being mischevious.
/// To allow honest signers to identify those responsible, signing is allowed
/// to continue, and dishonest signers will reveal themselves once they are
/// required to provide their partial signatures.
#[derive(Debug, Eq, PartialEq, Clone, Hash, Ord, PartialOrd)]
pub struct AggNonce {
    #[allow(missing_docs)]
    pub R1: MaybePoint,
    #[allow(missing_docs)]
    pub R2: MaybePoint,
}

impl AggNonce {
    /// Construct a new `AggNonce` from the given pair of public nonce points.
    pub fn new<T: Into<MaybePoint>>(R1: T, R2: T) -> AggNonce {
        AggNonce {
            R1: R1.into(),
            R2: R2.into(),
        }
    }

    /// Aggregates many partial public nonces together into an aggregated nonce.
    ///
    /// ```
    /// use musig2::{AggNonce, PubNonce};
    ///
    /// let key = |i: u8| { let mut b = [0u8; musig2::widths::SCALAR]; b[b.len() - 1] = i; secp::Scalar::try_from(b).unwrap() };
    ///
    /// let nonces: [PubNonce; 2] = [
    ///     PubNonce::new(key(1).base_point_mul(), key(2).base_point_mul()),
    ///     PubNonce::new(key(3).base_point_mul(), key(4).base_point_mul()),
    /// ];
    ///
    /// let expected = AggNonce::new(key(4).base_point_mul(), key(6).base_point_mul());
    ///
    /// assert_eq!(musig2::AggNonce::sum(&nonces), expected);
    /// assert_eq!(musig2::AggNonce::sum(nonces), expected);
    /// ```
    pub fn sum<T, I>(nonces: I) -> AggNonce
    where
        T: std::borrow::Borrow<PubNonce>,
        I: IntoIterator<Item = T>,
    {
        let (r1s, r2s): (Vec<Point>, Vec<Point>) = nonces
            .into_iter()
            .map(|pubnonce| (pubnonce.borrow().R1, pubnonce.borrow().R2))
            .unzip();

        AggNonce {
            R1: Point::sum(r1s),
            R2: Point::sum(r2s),
        }
    }

    /// Computes the nonce coefficient `b`, used to create the final nonce and signatures.
    ///
    /// Most use-cases will not need to invoke this method. Instead use
    /// [`sign_solo`][crate::sign_solo] or [`sign_partial`][crate::sign_partial]
    /// to create signatures.
    pub fn nonce_coefficient<S>(
        &self,
        aggregated_pubkey: impl Into<Point>,
        message: impl AsRef<[u8]>,
    ) -> S
    where
        S: From<MaybeScalar>,
    {
        let b = crate::ciphersuite::TaggedHash::new(crate::hash::tags::MUSIG_NONCECOEF)
            .update(&self.R1.serialize())
            .update(&self.R2.serialize())
            .update(&crate::curve::encode(aggregated_pubkey.into()))
            .update(message.as_ref())
            .to_scalar();

        S::from(b)
    }

    /// Computes the final public nonce point, published with the aggregated signature.
    /// If this point winds up at infinity (probably due to a mischevious signer), we
    /// instead return the generator point `G`.
    ///
    /// Most use-cases will not need to invoke this method. Instead use
    /// [`sign_solo`][crate::sign_solo] or [`sign_partial`][crate::sign_partial]
    /// to create signatures.
    /// `R = R1 + b*R2` as signing uses it. On P-521, libp521 rejects infinity
    /// for `R1`, `R2` and `R`, so this returns `None` for any of them; elsewhere
    /// it follows BIP-327 and never fails.
    pub(crate) fn checked_final_nonce(&self, nonce_coeff: impl Into<MaybeScalar>) -> Option<Point> {
        {
            let nonce_coeff: MaybeScalar = nonce_coeff.into();
            match (self.R1, self.R2) {
                (MaybePoint::Valid(_), MaybePoint::Valid(_)) => {}
                _ => return None,
            }
            // The aggregated nonce and its coefficient are public.
            match MaybePoint::lincomb_vartime([
                (self.R1, MaybeScalar::one()),
                (self.R2, nonce_coeff),
            ]) {
                MaybePoint::Valid(p) => Some(p),
                MaybePoint::Infinity => None,
            }
        }
    }

    /// Returns the nonce coefficient `b` and the final nonce `R = R1 + b*R2`,
    /// or `None` if `R1`, `R2` or `R` is infinity.
    ///
    /// `R1` and `R2` are checked before `b` is hashed: infinity serializes as
    /// 66 zero bytes, which also encode the finite point with `x = 0`, so
    /// hashing first would give `(∞, V)` and `((0, y), V)` the same `b`.
    pub(crate) fn checked_session_nonce(
        &self,
        aggregated_pubkey: impl Into<Point>,
        message: impl AsRef<[u8]>,
    ) -> Option<(MaybeScalar, Point)> {
        if self.R1.is_infinity() || self.R2.is_infinity() {
            return None;
        }
        let b: MaybeScalar = self.nonce_coefficient(aggregated_pubkey, message);
        self.checked_final_nonce(b).map(|r| (b, r))
    }

    /// Computes the final nonce point using the session nonce coefficient.
    pub fn final_nonce<P>(&self, nonce_coeff: impl Into<MaybeScalar>) -> P
    where
        P: From<Point>,
    {
        let nonce_coeff: MaybeScalar = nonce_coeff.into();
        let aggnonce_sum = self.R1 + (nonce_coeff * self.R2);
        P::from(match aggnonce_sum {
            MaybePoint::Infinity => Point::generator(),
            MaybePoint::Valid(p) => p,
        })
    }
}

mod encodings {
    use super::*;

    impl BinaryEncoding for SecNonce {
        type Serialized = [u8; SEC_NONCE_SIZE];

        /// Returns the binary serialization of `SecNonce`, which serializes
        /// both inner scalar values and the signing public key into a
        /// fixed-length array, the BIP327 format.
        ///
        fn to_bytes(&self) -> Self::Serialized {
            let scalar = crate::widths::SCALAR;
            let mut serialized = [0u8; SEC_NONCE_SIZE];
            serialized[..scalar].clone_from_slice(&self.k1.serialize());
            serialized[scalar..2 * scalar].clone_from_slice(&self.k2.serialize());
            serialized[2 * scalar..].clone_from_slice(&self.pubkey.serialize());
            serialized
        }

        /// Parses a `SecNonce` from a serialized byte slice: two non-zero
        /// scalars followed by the compressed public key the nonce is bound to.
        ///
        fn from_bytes(bytes: &[u8]) -> Result<Self, DecodeError<Self>> {
            if bytes.len() != SEC_NONCE_SIZE {
                return Err(DecodeError::bad_length(bytes.len()));
            }
            let scalar = crate::widths::SCALAR;
            let k1 = Scalar::from_slice(&bytes[..scalar])?;
            let k2 = Scalar::from_slice(&bytes[scalar..2 * scalar])?;
            let pubkey = Point::from_slice(&bytes[2 * scalar..])?;
            Ok(SecNonce { k1, k2, pubkey })
        }
    }

    impl BinaryEncoding for PubNonce {
        type Serialized = [u8; PUB_NONCE_SIZE];

        /// Returns the binary serialization of `PubNonce`, which serializes
        /// both inner points into a fixed-length 66-byte array.
        fn to_bytes(&self) -> Self::Serialized {
            let mut bytes = [0u8; PUB_NONCE_SIZE];
            bytes[..PUB_NONCE_SIZE / 2].clone_from_slice(&self.R1.serialize());
            bytes[PUB_NONCE_SIZE / 2..].clone_from_slice(&self.R2.serialize());
            bytes
        }

        /// Parses a `PubNonce` from a serialized byte slice. This byte slice should
        /// be 66 bytes long, and encode two compressed, non-infinity curve points.
        fn from_bytes(bytes: &[u8]) -> Result<Self, DecodeError<Self>> {
            if bytes.len() != PUB_NONCE_SIZE {
                return Err(DecodeError::bad_length(bytes.len()));
            }
            let R1 = Point::from_slice(&bytes[..PUB_NONCE_SIZE / 2])?;
            let R2 = Point::from_slice(&bytes[PUB_NONCE_SIZE / 2..])?;
            Ok(PubNonce { R1, R2 })
        }
    }

    impl BinaryEncoding for AggNonce {
        type Serialized = [u8; PUB_NONCE_SIZE];

        /// Returns the binary serialization of `AggNonce`, which serializes
        /// both inner points into a fixed-length array.
        ///
        fn to_bytes(&self) -> Self::Serialized {
            let half = PUB_NONCE_SIZE / 2;
            let mut serialized = [0u8; PUB_NONCE_SIZE];
            serialized[..half].clone_from_slice(&self.R1.serialize());
            serialized[half..].clone_from_slice(&self.R2.serialize());
            serialized
        }

        /// Parses an `AggNonce` from a serialized byte slice. This byte slice should
        /// be 66 bytes long, and encode two compressed (possibly infinity) curve points.
        fn from_bytes(bytes: &[u8]) -> Result<Self, DecodeError<Self>> {
            if bytes.len() != PUB_NONCE_SIZE {
                return Err(DecodeError::bad_length(bytes.len()));
            }
            let R1 = MaybePoint::from_slice(&bytes[..PUB_NONCE_SIZE / 2])?;
            let R2 = MaybePoint::from_slice(&bytes[PUB_NONCE_SIZE / 2..])?;
            Ok(AggNonce { R1, R2 })
        }
    }

    impl_encoding_traits!(SecNonce, SEC_NONCE_SIZE);
    impl_encoding_traits!(PubNonce, PUB_NONCE_SIZE);
    impl_encoding_traits!(AggNonce, PUB_NONCE_SIZE);

    // Do not implement Display for SecNonce.
    impl_hex_display!(PubNonce);
    impl_hex_display!(AggNonce);
}

impl<P> std::iter::Sum<P> for AggNonce
where
    P: std::borrow::Borrow<PubNonce>,
{
    /// Implements summation of partial public nonces into an aggregated nonce.
    ///
    /// ```
    /// use musig2::{AggNonce, PubNonce};
    ///
    /// let key = |i: u8| { let mut b = [0u8; musig2::widths::SCALAR]; b[b.len() - 1] = i; secp::Scalar::try_from(b).unwrap() };
    ///
    /// let nonces: [PubNonce; 2] = [
    ///     PubNonce::new(key(1).base_point_mul(), key(2).base_point_mul()),
    ///     PubNonce::new(key(3).base_point_mul(), key(4).base_point_mul()),
    /// ];
    ///
    /// let expected = AggNonce::new(key(4).base_point_mul(), key(6).base_point_mul());
    ///
    /// assert_eq!(nonces.iter().sum::<AggNonce>(), expected);
    /// assert_eq!(nonces.into_iter().sum::<AggNonce>(), expected);
    /// ```
    fn sum<I>(iter: I) -> Self
    where
        I: Iterator<Item = P>,
    {
        let refs = iter.collect::<Vec<P>>();
        AggNonce::sum(refs.iter().map(|nonce| nonce.borrow()))
    }
}

#[cfg(test)]
mod width_tests {
    use super::*;

    #[test]
    fn secnonce_zeroize_overwrites_scalars() {
        use zeroize::Zeroize as _;
        let mut secnonce = sample_secnonce();
        assert_ne!(secnonce.k1, Scalar::one());
        secnonce.zeroize();
        assert_eq!(secnonce.k1, Scalar::one());
        assert_eq!(secnonce.k2, Scalar::one());
    }

    fn sample_secnonce() -> SecNonce {
        SecNonce::new(
            Scalar::try_from(0x1111_u128).unwrap(),
            Scalar::try_from(0x2222_u128).unwrap(),
            Scalar::try_from(0x3333_u128).unwrap().base_point_mul(),
        )
    }

    #[test]
    fn nonces_format_and_parse_on_every_backend() {
        let secnonce = sample_secnonce();
        let hex = format!("{:x}", secnonce);
        assert_eq!(hex.len(), 2 * SEC_NONCE_SIZE);
        assert_eq!(hex.parse::<SecNonce>().unwrap(), secnonce);
        assert!(format!("{:?}", secnonce).contains(&format!("{:x}", secnonce.pubkey)));

        let pubnonce = secnonce.public_nonce();
        let hex = pubnonce.to_string();
        assert_eq!(hex.len(), 2 * PUB_NONCE_SIZE);
        assert_eq!(hex.parse::<PubNonce>().unwrap(), pubnonce);
        assert!(format!("{:?}", pubnonce).contains(&format!("{:x}", pubnonce.R1)));
    }

    #[test]
    fn agg_nonce_with_infinity_round_trips() {
        let generator = MaybePoint::Valid(Point::generator());
        for agg in [
            AggNonce::new(MaybePoint::Infinity, generator),
            AggNonce::new(generator, MaybePoint::Infinity),
            AggNonce::new(MaybePoint::Infinity, MaybePoint::Infinity),
        ] {
            // libp521 gives infinity no encoding: on P-521 its zero bytes are
            // the finite point x = 0, and signing rejects an infinite column.

            {
                let decoded = AggNonce::from_bytes(&agg.to_bytes()).unwrap();
                assert!(matches!(decoded.R1, MaybePoint::Valid(_)));
                assert!(matches!(decoded.R2, MaybePoint::Valid(_)));
                assert_eq!(agg.to_string().len(), 2 * PUB_NONCE_SIZE);
                continue;
            }
            #[allow(unreachable_code)]
            {
                assert_eq!(AggNonce::from_bytes(&agg.to_bytes()).unwrap(), agg);
                assert_eq!(agg.to_string().parse::<AggNonce>().unwrap(), agg);
                assert_eq!(agg.to_string().len(), 2 * PUB_NONCE_SIZE);
                assert!(format!("{:?}", agg).contains("Infinity"));
            }
        }
    }

    #[test]
    fn infinite_column_is_rejected_before_the_binding_hash() {
        let v = MaybePoint::Valid(Point::generator());
        let x0 = MaybePoint::Valid(Point::from_slice(&[0u8; 66]).unwrap());
        let infinite = AggNonce::new(MaybePoint::Infinity, v);
        let finite = AggNonce::new(x0, v);
        let q = Point::generator();
        let m = b"x = 0";

        // The two nonces serialize alike, so they share a binding coefficient.
        assert_eq!(infinite.to_bytes(), finite.to_bytes());
        let b_inf: MaybeScalar = infinite.nonce_coefficient(q, m);
        let b_fin: MaybeScalar = finite.nonce_coefficient(q, m);
        assert_eq!(b_inf, b_fin);

        assert!(infinite.checked_session_nonce(q, m).is_none());
        assert!(AggNonce::new(v, MaybePoint::Infinity)
            .checked_session_nonce(q, m)
            .is_none());
        assert!(finite.checked_session_nonce(q, m).is_some());
    }
}
