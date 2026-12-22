use secp::{MaybePoint, MaybeScalar, Point, Scalar, G};
use std::collections::HashMap;

use crate::errors::{DecodeError, InvalidSecretKeysError, KeyAggError, TweakError};
use crate::BinaryEncoding;

use subtle::ConstantTimeEq as _;

/// Represents an aggregated and tweaked public key.
///
/// A set of pubkeys can be aggregated into a `KeyAggContext` which
/// allows co-signers to cooperatively sign data.
///
/// `KeyAggContext` is essentially a sequence of pubkeys and tweaks
/// which determine a final aggregated key, with which the whole
/// cohort can cooperatively sign messages.
///
/// See [`KeyAggContext::with_tweak`] to learn
/// more about tweaking.
#[derive(Debug, Clone)]
pub struct KeyAggContext {
    /// The aggregated pubkey point `Q`.
    pub(crate) pubkey: Point,

    /// The component individual pubkeys in their original order.
    pub(crate) ordered_pubkeys: Vec<Point>,

    /// A map of pubkeys to their indexes in the [`ordered_pubkeys`][Self::ordered_pubkeys]
    /// field.
    pub(crate) pubkey_indexes: HashMap<Point, usize>,

    /// Cached key aggregation coefficients of individual pubkeys, in the
    /// same order as `ordered_pubkeys`.
    pub(crate) key_coefficients: Vec<MaybeScalar>,

    /// A cache of effective individual pubkeys, i.e. `pubkey * self.key_coefficient(pubkey)`.
    pub(crate) effective_pubkeys: Vec<MaybePoint>,

    pub(crate) parity_acc: subtle::Choice, // false means g=1, true means g=n-1
    pub(crate) tweak_acc: MaybeScalar,     // None means zero.
}

impl KeyAggContext {
    /// Constructs a key aggregation context for a given set of pubkeys.
    /// The order in which the pubkeys are presented by the iterator will be preserved.
    /// A specific ordering of pubkeys will uniquely determine the aggregated public key.
    ///
    /// If the same keys are provided again in a different sorting order, a different
    /// aggregated pubkey will result. We recommended to sort keys ahead of time
    /// in some deterministic fashion before constructing a `KeyAggContext`.
    ///
    /// ```
    /// use secp::Point as PublicKey;
    /// use musig2::KeyAggContext;
    ///
    /// let key = |i: u8| { let mut b = [0u8; musig2::widths::SCALAR]; b[b.len() - 1] = i; secp::Scalar::try_from(b).unwrap() };
    ///
    /// let mut pubkeys: [PublicKey; 3] = [key(2), key(3), key(5)].map(|k| k.base_point_mul().into());
    ///
    /// let key_agg_ctx = KeyAggContext::new(pubkeys)
    ///     .expect("error aggregating pubkeys");
    ///
    /// pubkeys.sort();
    /// let sorted_key_agg_ctx = KeyAggContext::new(pubkeys).unwrap();
    ///
    /// let pk: PublicKey = key_agg_ctx.aggregated_pubkey();
    /// let pk_sorted: PublicKey = sorted_key_agg_ctx.aggregated_pubkey();
    /// assert_ne!(pk, pk_sorted);
    /// ```
    ///
    /// Multiple copies of the same public key are also accepted. They will
    /// be aggregated together and all signers will be expected to provide
    /// valid signatures from their key.
    ///
    /// Signers will be identified by their index from zero. The first key
    /// returned from the `pubkeys` iterator will be signer `0`. The second
    /// key will be index `1`, and so on. It is important that the caller can
    /// clearly identify every signer, so that they know who to blame if
    /// a signing contribution (e.g. a partial signature) is invalid.
    ///
    /// Returns an error if `pubkeys` is empty or the aggregated key is the
    /// point at infinity.
    pub fn new<I, P>(pubkeys: I) -> Result<Self, KeyAggError>
    where
        I: IntoIterator<Item = P>,
        P: Into<Point>,
    {
        let ordered_pubkeys: Vec<Point> = pubkeys.into_iter().map(|p| p.into()).collect();
        if ordered_pubkeys.is_empty() {
            return Err(KeyAggError);
        }

        // libp521 requires at least two distinct signers.

        if ordered_pubkeys.len() < 2
            || (1..ordered_pubkeys.len())
                .any(|i| ordered_pubkeys[..i].contains(&ordered_pubkeys[i]))
        {
            return Err(KeyAggError);
        }
        assert!(
            ordered_pubkeys.len() <= u32::MAX as usize,
            "max number of pubkeys is u32::MAX"
        );

        // If all pubkeys are the same, `pk2` will be set to `None`, indicating
        // that every public key `X` should be tweaked with a coefficient `H_agg(L, X)`
        // to prevent collisions (See appendix B of the musig2 paper).
        //
        // libp521 instead gives the weight one to the key at index 1, which
        // is distinct from index 0 because duplicates are rejected above.

        let pk2: Option<&Point> = ordered_pubkeys.get(1);

        let pk_list_hash = hash_pubkeys(&ordered_pubkeys);

        let (effective_pubkeys, key_coefficients): (Vec<MaybePoint>, Vec<MaybeScalar>) =
            ordered_pubkeys
                .iter()
                .map(|&pubkey| {
                    let key_coeff =
                        compute_key_aggregation_coefficient(&pk_list_hash, &pubkey, pk2);
                    // Keys and coefficients are public.
                    (
                        MaybePoint::lincomb_vartime([(pubkey.into(), key_coeff)]),
                        key_coeff,
                    )
                })
                .unzip();

        let aggregated_pubkey = MaybePoint::sum(&effective_pubkeys).not_inf()?;

        let pubkey_indexes = HashMap::from_iter(
            ordered_pubkeys
                .iter()
                .copied()
                .enumerate()
                .map(|(i, pk)| (pk, i)),
        );

        Ok(KeyAggContext {
            pubkey: aggregated_pubkey,
            ordered_pubkeys,
            pubkey_indexes,
            key_coefficients,
            effective_pubkeys,
            parity_acc: subtle::Choice::from(0),
            tweak_acc: MaybeScalar::Zero,
        })
    }

    /// Tweak the key aggregation context with a specific scalar tweak value.
    ///
    /// 'Tweaking' is the practice of committing a key to an agreed-upon scalar
    /// value, such as a SHA256 hash. In Bitcoin contexts, this is used for
    /// [taproot](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki)
    /// script commitments, or
    /// [BIP32 key derivation](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki).
    ///
    /// Signatures created using the resulting tweaked key aggregation context will be
    /// bound to this tweak value.
    ///
    /// A verifier can later prove that the signer(s) committed to this value
    /// if the `tweak` value was itself generated by committing to the public key,
    /// e.g. by hashing the aggregated public key.
    ///
    /// The `is_xonly` argument determines whether the tweak should be applied to
    /// the plain aggregated pubkey, or to the even-parity (i.e. x-only) aggregated
    /// pubkey. `is_xonly` should be true for applying Bitcoin taproot commitments,
    /// and false for applying BIP32 key derivation tweaks.
    ///
    /// The tweak must be an integer `t` in the BIP327 range `0 <= t < n`.
    /// A zero tweak is valid. Returns an error if the tweak is out of range
    /// or if the tweaked public key would be the point at infinity.
    ///
    /// ```
    /// use secp::{Point as PublicKey, Scalar as SecretKey};
    /// use musig2::KeyAggContext;
    ///
    /// let key = |i: u8| { let mut b = [0u8; musig2::widths::SCALAR]; b[b.len() - 1] = i; secp::Scalar::try_from(b).unwrap() };
    ///
    /// let pubkeys: [PublicKey; 2] = [key(2), key(3)].map(|k| k.base_point_mul().into());
    ///
    /// let tweak: SecretKey = key(7);
    ///
    /// let key_agg_ctx = KeyAggContext::new(pubkeys)
    ///     .unwrap()
    ///     .with_tweak(tweak, false)
    ///     .unwrap();
    ///
    /// let aggregated_pubkey: PublicKey = key_agg_ctx.aggregated_pubkey_untweaked();
    /// assert_eq!(aggregated_pubkey, KeyAggContext::new(pubkeys).unwrap().aggregated_pubkey());
    /// ```
    pub fn with_tweak(
        self,
        tweak: impl Into<MaybeScalar>,
        is_xonly: bool,
    ) -> Result<Self, TweakError> {
        if is_xonly {
            self.with_xonly_tweak(tweak)
        } else {
            self.with_plain_tweak(tweak)
        }
    }

    /// Iteratively applies tweaks to the aggregated pubkey. See [`KeyAggContext::with_tweak`].
    pub fn with_tweaks<S, I>(mut self, tweaks: I) -> Result<Self, TweakError>
    where
        I: IntoIterator<Item = (S, bool)>,
        S: Into<MaybeScalar>,
    {
        for (tweak, is_xonly) in tweaks.into_iter() {
            self = self.with_tweak(tweak, is_xonly)?;
        }
        Ok(self)
    }

    /// Same as `self.with_tweak(tweak, false)`. See [`KeyAggContext::with_tweak`].
    /// A zero tweak is valid and leaves the aggregate key unchanged.
    pub fn with_plain_tweak(self, tweak: impl Into<MaybeScalar>) -> Result<Self, TweakError> {
        let tweak = tweak.into();

        // Q' = Q + t*G
        let tweaked_pubkey = (self.pubkey + (tweak * G)).not_inf()?;

        // tacc' = t + tacc
        let new_tweak_acc = self.tweak_acc + tweak;

        Ok(KeyAggContext {
            pubkey: tweaked_pubkey,
            tweak_acc: new_tweak_acc,
            ..self
        })
    }

    /// Same as `self.with_tweak(tweak, true)`. See [`KeyAggContext::with_tweak`].
    /// A zero tweak is valid and can still normalize an odd aggregate key.
    pub fn with_xonly_tweak(self, tweak: impl Into<MaybeScalar>) -> Result<Self, TweakError> {
        // libp521 has no x-only keys, so no x-only tweak.

        {
            let _ = (self, tweak);
            Err(TweakError)
        }
    }

    /// Returns the aggregated public key, converted to a given type.
    ///
    /// ```
    /// use secp::Point as PublicKey;
    /// use musig2::KeyAggContext;
    ///
    /// let key = |i: u8| { let mut b = [0u8; musig2::widths::SCALAR]; b[b.len() - 1] = i; secp::Scalar::try_from(b).unwrap() };
    ///
    /// let pubkeys: Vec<PublicKey> = [key(2), key(3), key(5)].iter().map(|k| k.base_point_mul().into()).collect();
    ///
    /// let key_agg_ctx = KeyAggContext::new(pubkeys).unwrap();
    /// let aggregated_pubkey: PublicKey = key_agg_ctx.aggregated_pubkey();
    /// ```
    ///
    /// If any tweaks have been applied to the `KeyAggContext`, the the pubkey
    /// returned by this method will be the tweaked aggregate public key, and
    /// not the plain aggregated key.
    pub fn aggregated_pubkey<T: From<Point>>(&self) -> T {
        T::from(self.pubkey)
    }

    /// Returns the aggregated pubkey without any tweaks.
    ///
    /// ```
    /// use secp::{Point as PublicKey, Scalar as SecretKey};
    /// use musig2::KeyAggContext;
    ///
    /// let key = |i: u8| { let mut b = [0u8; musig2::widths::SCALAR]; b[b.len() - 1] = i; secp::Scalar::try_from(b).unwrap() };
    ///
    /// let pubkeys: [PublicKey; 2] = [key(2), key(3)].map(|k| k.base_point_mul().into());
    ///
    /// let tweak: SecretKey = key(7);
    ///
    /// // libp521 has no x-only tweaks, so P-521 applies the plain tweak.
    /// let key_agg_ctx = KeyAggContext::new(pubkeys).unwrap();
    ///
    /// let key_agg_ctx = key_agg_ctx.with_tweak(tweak, false).unwrap();
    ///
    /// let aggregated_pubkey: PublicKey = key_agg_ctx.aggregated_pubkey_untweaked();
    ///
    /// assert_eq!(
    ///     aggregated_pubkey,
    ///     KeyAggContext::new(pubkeys).unwrap().aggregated_pubkey(),
    /// )
    /// ```
    pub fn aggregated_pubkey_untweaked<T: From<Point>>(&self) -> T {
        let untweaked = (self.pubkey - self.tweak_acc * G).negate_if(self.parity_acc);
        T::from(untweaked.unwrap()) // Can never be infinity
    }

    /// Returns the sum of all tweaks applied so far to this `KeyAggContext`.
    /// Returns `None` if the tweak sum is zero i.e. if no tweaks have been
    /// applied, or if the tweaks canceled each other out (by summing to zero).
    pub fn tweak_sum<T: From<Scalar>>(&self) -> Option<T> {
        self.tweak_acc.into_option().map(T::from)
    }

    /// Returns a read-only reference to the ordered set of public keys
    /// which this `KeyAggContext` was created with.
    /// The roster digest `L`, as key aggregation computed it.
    pub(crate) fn key_list_hash(&self) -> Vec<u8> {
        hash_pubkeys(&self.ordered_pubkeys)
    }

    /// The ordered public keys used to construct this context.
    pub fn pubkeys(&self) -> &[Point] {
        &self.ordered_pubkeys
    }

    /// Looks up the index of a given pubkey in the key aggregation group.
    /// Returns `None` if the key is not a member of the group.
    pub fn pubkey_index(&self, pubkey: impl Into<Point>) -> Option<usize> {
        self.pubkey_indexes.get(&pubkey.into()).copied()
    }

    /// Returns the public key for a given signer's index.
    ///
    /// Keys are best identified by their index from zero, because
    /// MuSig allows more than one signer to share the same public key.
    pub fn get_pubkey<T: From<Point>>(&self, index: usize) -> Option<T> {
        self.ordered_pubkeys.get(index).copied().map(T::from)
    }

    /// Finds the key coefficient for a given public key. Returns `None` if
    /// the given `pubkey` is not part of the aggregated key. This coefficient
    /// is the same for any two copies of the same public key.
    ///
    /// Key coefficients are multiplicative tweaks applied to each public key
    /// in an aggregated MuSig key. They prevent rogue key attacks by ensuring that
    /// signers cannot effectively compute their public key as a function of the
    /// pubkeys of other signers.
    ///
    /// The key coefficient is computed by hashing the public key `X` with a hash of
    /// the ordered set of all public keys in the signing group, denoted `L`.
    /// `KeyAggContext` caches these coefficients on instantiation.
    pub fn key_coefficient(&self, pubkey: impl Into<Point>) -> Option<MaybeScalar> {
        let index = self.pubkey_index(pubkey)?;
        Some(self.key_coefficients[index])
    }

    /// Finds the effective pubkey for a given individual pubkey. This is
    /// essentially the same as `pubkey * key_agg_ctx.key_coefficient(pubkey)`,
    /// except it is faster than recomputing it manually because the `key_agg_ctx`
    /// caches this value internally.
    ///
    /// Returns `None` if the given `pubkey` is not part of the aggregated key.
    pub fn effective_pubkey<T: From<MaybePoint>>(&self, pubkey: impl Into<Point>) -> Option<T> {
        let index = self.pubkey_index(pubkey)?;
        Some(T::from(self.effective_pubkeys[index]))
    }

    /// Compute the aggregated secret key for the [`KeyAggContext`] given an ordered
    /// set of secret keys. Returns [`InvalidSecretKeysError`] if the secret keys do not
    /// align with the ordered set of pubkeys intially given to the [`KeyAggContext`],
    /// which can be checked via the [`KeyAggContext::pubkeys`] method.
    pub fn aggregated_seckey<T: From<Scalar>>(
        &self,
        seckeys: impl IntoIterator<Item = Scalar>,
    ) -> Result<T, InvalidSecretKeysError> {
        let mut group_seckey = MaybeScalar::Zero;
        for (i, seckey) in seckeys.into_iter().enumerate() {
            let key_coeff = *self.key_coefficients.get(i).ok_or(InvalidSecretKeysError)?;
            group_seckey += seckey * key_coeff;
        }
        group_seckey = group_seckey.negate_if(self.parity_acc);

        let group_tweaked_seckey = (group_seckey + self.tweak_acc).not_zero()?;

        if group_tweaked_seckey * G != self.pubkey {
            return Err(InvalidSecretKeysError);
        }

        Ok(T::from(group_tweaked_seckey))
    }
}

/// Hash the ordered packed public keys to libp521's 64-byte list digest.
fn hash_pubkeys<P: std::borrow::Borrow<Point>>(ordered_pubkeys: &[P]) -> Vec<u8> {
    // One field: the keys concatenated. libp521 takes 64 bytes.
    let roster: Vec<u8> = ordered_pubkeys
        .iter()
        .flat_map(|pubkey| pubkey.borrow().serialize())
        .collect();

    crate::ciphersuite::TaggedHash::new(crate::hash::tags::KEYAGG_LIST)
        .update(&roster)
        .to_vec(64)
}

fn compute_key_aggregation_coefficient(
    pk_list_hash: &[u8],
    pubkey: &Point,
    pk2: Option<&Point>,
) -> MaybeScalar {
    if pk2.is_some_and(|pk2| pubkey == pk2) {
        return MaybeScalar::one();
    }

    crate::ciphersuite::TaggedHash::new(crate::hash::tags::KEYAGG_COEFF)
        .update(pk_list_hash)
        .update(&pubkey.serialize())
        .to_scalar()
}

impl PartialEq for KeyAggContext {
    fn eq(&self, other: &Self) -> bool {
        self.ordered_pubkeys == other.ordered_pubkeys
            && bool::from(self.parity_acc.ct_eq(&other.parity_acc))
            && self.tweak_acc == other.tweak_acc
    }
}

impl Eq for KeyAggContext {}

impl BinaryEncoding for KeyAggContext {
    type Serialized = Vec<u8>;

    /// Serializes a key aggregation context object into binary format.
    ///
    /// This is a variable-length encoding of the following fields:
    ///
    /// - `header_byte` (1 byte)
    ///     - Lowest order bit is always zero: libp521 has no "x-only" tweaks,
    ///       so the aggregated pubkey is never negated.
    ///     - Second lowest order bit is set if there is an accumulated tweak value
    ///       present in the serialization.
    ///     - The other bits are zero. Decoding rejects a header byte with any
    ///       bit set except the second lowest.
    /// - `tweak_acc` \[optional\] ([`widths::SCALAR`](crate::widths::SCALAR) bytes)
    ///     - A non-zero scalar representing the accumulated value of prior tweaks.
    ///     - Present only if `header_byte & 0b10 != 0`.
    /// - `n_pubkey` (4 bytes)
    ///     - Big-endian encoded `u32`, describing the number of pubkeys which are
    ///       to follow.
    /// - `ordered_pubkeys` ([`widths::POINT`](crate::widths::POINT) * `n_pubkey` bytes)
    ///     - The public keys needed to reconstruct the `KeyAggContext`, in the same
    ///       order in which they were originally presented.
    ///
    /// This is a custom data format, not drawn from any standards. An identical
    /// `KeyAggContext` can be reconstructed from this binary representation using
    /// [`KeyAggContext::from_bytes`].
    ///
    /// This is also the serialization implemented for [`serde::Serialize`] and
    /// [`serde::Deserialize`] if the `serde` feature of this crate is enabled.
    fn to_bytes(&self) -> Self::Serialized {
        let parity_acc_bit = self.parity_acc.unwrap_u8();
        let tweak_acc_bit = u8::from(!self.tweak_acc.is_zero());

        let n_pubkey = self.ordered_pubkeys.len();
        let total_len = 1
            + 4
            + (crate::widths::SCALAR * (tweak_acc_bit as usize))
            + (n_pubkey * crate::widths::POINT);

        let mut serialized = Vec::<u8>::with_capacity(total_len);

        let header_byte = (tweak_acc_bit << 1) | parity_acc_bit;
        serialized.push(header_byte);

        if tweak_acc_bit != 0 {
            serialized.extend_from_slice(&self.tweak_acc.serialize());
        }

        serialized.extend_from_slice(&(n_pubkey as u32).to_be_bytes());
        for pubkey in self.ordered_pubkeys.iter() {
            serialized.extend_from_slice(&pubkey.serialize());
        }

        serialized
    }

    /// Deserializes a `KeyAggContext` from its binary serialization.
    /// See [`KeyAggContext::to_bytes`] for a description of the
    /// expected binary format.
    fn from_bytes(bytes: &[u8]) -> Result<Self, DecodeError<Self>> {
        // minimum length: 1 byte header + 4 byte n_pubkey + one pubkey
        if bytes.len() < 5 + crate::widths::POINT {
            return Err(DecodeError::bad_length(bytes.len()));
        }

        // libp521 has no x-only tweaks, so the parity bit is never set by
        // `to_bytes`. Accepting it would decode a context whose aggregated
        // key is the negation of the one the roster gives.
        let header_byte = bytes[0];
        if header_byte & !0b10 != 0 {
            return Err(DecodeError::custom("unknown bits in the header byte"));
        }
        let mut cursor: usize = 1;

        // Decode tweak_acc if present.
        let tweak_acc = if header_byte & 0b10 != 0 {
            // A zero accumulator is encoded by omitting this field, so if the
            // field is present it must be a non-zero scalar.
            let end = cursor + crate::widths::SCALAR;
            if bytes.len() < end + 4 + crate::widths::POINT {
                return Err(DecodeError::bad_length(bytes.len()));
            }
            let tweak_acc = Scalar::from_slice(&bytes[cursor..end])?;
            cursor = end;
            MaybeScalar::Valid(tweak_acc)
        } else {
            MaybeScalar::Zero
        };

        let n_pubkey_bytes = <[u8; 4]>::try_from(&bytes[cursor..cursor + 4]).unwrap();
        let n_pubkey = u32::from_be_bytes(n_pubkey_bytes) as usize;
        cursor += 4;

        // wrong number of bytes remaining for the specified number of pubkeys.
        if bytes.len() - cursor != n_pubkey * crate::widths::POINT {
            return Err(DecodeError::bad_length(bytes.len()));
        }

        let pubkeys: Vec<Point> = bytes[cursor..]
            .chunks_exact(crate::widths::POINT)
            .map(Point::from_slice)
            .collect::<Result<_, _>>()?;

        let key_agg_ctx = KeyAggContext::new(pubkeys)?;

        match tweak_acc {
            MaybeScalar::Zero => Ok(key_agg_ctx),
            MaybeScalar::Valid(t) => Ok(key_agg_ctx.with_plain_tweak(t)?),
        }
    }
}

impl_encoding_traits!(KeyAggContext);
impl_hex_display!(KeyAggContext);
