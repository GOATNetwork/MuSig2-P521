use once_cell::sync::Lazy;
use subtle::{ConditionallySelectable, ConstantTimeEq, ConstantTimeGreater};

use super::errors::{InvalidScalarBytes, InvalidScalarString, ZeroScalarError};
use super::{MaybePoint, Point};

pub use crate::backend::SCALAR_BYTES;
use crate::backend::{scalar_from_be, SCALAR_HALF_ORDER, SCALAR_MAX};

static SCALAR_ONE: Lazy<Scalar> = Lazy::new(|| {
    let mut bytes = [0u8; SCALAR_BYTES];
    bytes[SCALAR_BYTES - 1] = 1;
    scalar_from_be(&bytes).unwrap()
});

static SCALAR_TWO: Lazy<Scalar> = Lazy::new(|| {
    let mut bytes = [0u8; SCALAR_BYTES];
    bytes[SCALAR_BYTES - 1] = 2;
    scalar_from_be(&bytes).unwrap()
});

/// Represents a non-zero scalar in the range `[1, n)` where `n` is the order
/// of the P-521 curve. A `Scalar` can be:
///
/// - added, negated, subtracted, and multiplied with other `Scalar` instances.
/// - added, negated, subtracted, and multiplied with [`MaybeScalar`].
/// - multiplied with [`Point`].
/// - multiplied with [`MaybePoint`].
///
/// ...using the normal Rust arithemtic operators `+`, `-` and `*`. Such operations
/// are commutative, i.e. `a * b = b * a` and `a + b = b + a` in call cases.
///
/// Depending on the types involved in an operation, certain operators will produce
/// different result types which should be handled depending on your use case. For
/// instance, adding two `Scalar`s results in a [`MaybeScalar`], because the two
/// `Scalar`s may be additive inverses of each other and their output would result
/// in [`MaybeScalar::Zero`] when taken mod `n`.
#[derive(Copy, Clone)]

pub struct Scalar {
    pub(crate) inner: p521::NonZeroScalar,
}

impl Scalar {
    /// Returns a valid `Scalar` with a value of 1.
    pub fn one() -> Scalar {
        *SCALAR_ONE
    }

    /// Returns a valid `Scalar` with a value of two.
    pub fn two() -> Scalar {
        *SCALAR_TWO
    }

    /// Returns half of the curve order `n`, specifically `n >> 1`.
    pub fn half_order() -> Scalar {
        *SCALAR_HALF_ORDER
    }

    /// Returns a valid `Scalar` with the maximum possible value less
    /// than the curve order, `n - 1`.
    pub fn max() -> Scalar {
        *SCALAR_MAX
    }

    /// Returns `subtle::Choice::from(1)` if this scalar is strictly greater
    /// than half the curve order; i.e if `self > (n >> 1)`.
    ///
    /// This is used to reduce malleability of ECDSA signatures, whose `s` values
    /// could be considered valid if they are either `s` or `n - s`. Converting
    /// the `s` value using [`Scalar::to_low`] and checking it using
    /// [`Scalar::is_high`] upon verification fixes this ambiguity.
    ///
    /// Beware that leaking timing information about this bit may expose a bit
    /// of information about the scalar.
    pub fn is_high(&self) -> subtle::Choice {
        self.ct_gt(&Self::half_order())
    }

    /// If [`self.is_high()`][Self::is_high], this returns `-self`. Otherwise, returns
    /// the scalar unchanged.
    ///
    /// This is used to reduce malleability of ECDSA signatures, whose `s` values
    /// could be considered valid if they are either `s` or `n - s`. Converting
    /// the `s` value using [`Scalar::to_low`] and checking it using
    /// [`Scalar::is_high`] upon verification fixes this ambiguity.
    pub fn to_low(self) -> Scalar {
        let choice = self.ct_gt(&Self::half_order());
        Scalar::conditional_select(&self, &(-self), choice)
    }

    /// Generates a new random scalar from the given CSPRNG.
    #[cfg(feature = "rand")]
    pub fn random<R: rand::RngCore + rand::CryptoRng>(rng: &mut R) -> Scalar {
        let inner = {
            // Rejection sampling over the scalar width. RustCrypto 0.14 takes
            // rand_core 0.10 RNGs, so draw bytes from the rand 0.8 RNG here.
            let mut bytes = p521::FieldBytes::default();
            loop {
                rng.fill_bytes(&mut bytes);

                {
                    bytes[0] &= 0x01;
                }
                if let Some(nz) = p521::NonZeroScalar::from_repr(bytes).into_option() {
                    break nz;
                }
            }
        };

        Scalar::from(inner)
    }

    /// Parses a non-zero scalar in the range `[1, n)` from a given byte slice,
    /// which must be exactly 32-byte long and must represent the scalar in
    /// big-endian format.
    pub fn from_slice(bytes: &[u8]) -> Result<Self, InvalidScalarBytes> {
        let inner = p521::NonZeroScalar::try_from(bytes).map_err(|_| InvalidScalarBytes)?;

        Ok(Scalar::from(inner))
    }

    /// Parses a `Scalar` from a 66-byte hex string representation.
    pub fn from_hex(hex: &str) -> Result<Self, InvalidScalarString> {
        hex.parse()
    }

    /// Multiplies the P-521 base point by this scalar. This is how
    /// public keys (points) are derived from private keys (scalars).
    /// Since this scalar is non-zero, the point derived from base-point
    /// multiplication is also guaranteed to be valid.
    pub fn base_point_mul(&self) -> Point {
        let inner = p521::PublicKey::from_secret_scalar(&self.inner);

        Point::from(inner)
    }

    /// Negates the scalar in constant-time if the given parity bit is a 1.
    pub fn negate_if(self, parity: subtle::Choice) -> Scalar {
        Scalar::conditional_select(&self, &(-self), parity)
    }

    /// Returns the multiplicative inverse modulo the P-521 group order.
    pub fn invert(self) -> Scalar {
        use p521::elliptic_curve::ops::Invert as _;
        Self::from(p521::NonZeroScalar::from(self).invert())
    }
}

/// Compares two slices lexicographically in constant time whose
/// elements can be ordered in constant time.
///
/// Returns:
///
/// - `Ordering::Less` if `lhs < rhs`
/// - `Ordering::Equal` if `lhs == rhs`
/// - `Ordering::Greater` if `lhs > rhs`
///
/// Duplicated from [This PR](https://github.com/dalek-cryptography/subtle/pull/116).
pub(crate) fn ct_slice_lex_cmp<T>(lhs: &[T], rhs: &[T]) -> std::cmp::Ordering
where
    T: ConstantTimeEq + ConstantTimeGreater,
{
    let mut whole_slice_is_eq = subtle::Choice::from(1);
    let mut whole_slice_is_gt = subtle::Choice::from(0);

    // Zip automatically stops iterating once one of the zipped
    // iterators has been exhausted.
    for (v1, v2) in lhs.iter().zip(rhs.iter()) {
        // If the previous elements in the array were all equal, but `v1 > v2` in this
        // position, then `lhs` is deemed to be greater than `rhs`.
        //
        // We want `whole_slice_is_gt` to remain true if we ever found this condition,
        // but since we're aiming for constant-time, we cannot break the loop.
        whole_slice_is_gt |= whole_slice_is_eq & v1.ct_gt(&v2);

        // Track whether all elements in the slices up to this point are equal.
        whole_slice_is_eq &= v1.ct_eq(&v2);
    }

    let l_len = lhs.len() as u64;
    let r_len = rhs.len() as u64;
    let lhs_is_longer = l_len.ct_gt(&r_len);
    let rhs_is_longer = r_len.ct_gt(&l_len);

    // Fallback: lhs < rhs
    let mut order = std::cmp::Ordering::Less;

    // both slices up to `min(l_len, r_len)` were equal.
    order.conditional_assign(&std::cmp::Ordering::Equal, whole_slice_is_eq);

    // `rhs` is a prefix of `lhs`. `lhs` is lexicographically greater.
    order.conditional_assign(
        &std::cmp::Ordering::Greater,
        whole_slice_is_eq & lhs_is_longer,
    );

    // `lhs` is a prefix of `rhs`. `rhs` is lexicographically greater.
    order.conditional_assign(&std::cmp::Ordering::Less, whole_slice_is_eq & rhs_is_longer);

    // `lhs` contains the earliest strictly-greater element.
    order.conditional_assign(&std::cmp::Ordering::Greater, whole_slice_is_gt);

    order
}

/// Represents an elliptic curve scalar value which might be zero.
/// Supports all the same constant-time arithmetic operators supported
/// by [`Scalar`].
///
/// `MaybeScalar` should only be used in cases where it is possible for
/// an input to be zero. In all possible cases, using [`Scalar`] is more
/// appropriate. The output of arithmetic operations with non-zero `Scalar`s
/// can result in a `MaybeScalar` - for example, adding two scalars together
/// linearly.
///
/// ```
/// use secp::{MaybeScalar, Scalar};
///
/// let maybe_scalar: MaybeScalar = Scalar::one() + Scalar::one();
/// ```
///
/// This is because the two scalars might represent values which are additive
/// inverses of each other (i.e. `x + (-x)`), so the output of their addition
/// can result in zero, which must be checked for by the caller where
/// appropriate.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum MaybeScalar {
    Zero,
    Valid(Scalar),
}

use MaybeScalar::*;

impl MaybeScalar {
    /// Returns a valid `MaybeScalar` with a value of 1.
    pub fn one() -> MaybeScalar {
        Valid(Scalar::one())
    }

    /// Returns a valid `MaybeScalar` with a value of two.
    pub fn two() -> MaybeScalar {
        Valid(Scalar::two())
    }

    /// Returns half of the curve order `n`, specifically `n >> 1`.
    pub fn half_order() -> MaybeScalar {
        Valid(Scalar::half_order())
    }

    /// Returns a valid `MaybeScalar` with the maximum possible value less
    /// than the curve order, `n - 1`.
    pub fn max() -> MaybeScalar {
        Valid(Scalar::max())
    }

    /// Returns true if this scalar represents zero.
    pub fn is_zero(&self) -> bool {
        self == &Zero
    }

    /// Returns `subtle::Choice::from(1)` if this scalar is strictly greater
    /// than half the curve order; i.e if `self > (n >> 1)`.
    ///
    /// This is used to reduce malleability of ECDSA signatures, whose `s` values
    /// could be considered valid if they are either `s` or `n - s`. Converting
    /// the `s` value using [`MaybeScalar::to_low`] and checking it using
    /// [`MaybeScalar::is_high`] upon verification fixes this ambiguity.
    ///
    /// Beware that leaking timing information about this bit may expose a bit
    /// of information about the scalar.
    pub fn is_high(&self) -> subtle::Choice {
        self.ct_gt(&Self::half_order())
    }

    /// If [`self.is_high()`][Self::is_high], this returns `-self`. Otherwise,
    /// returns the original scalar unchanged.
    ///
    /// This is used to reduce malleability of ECDSA signatures, whose `s` values
    /// could be considered valid if they are either `s` or `n - s`. Converting
    /// the `s` value using [`MaybeScalar::to_low`] and checking it using
    /// [`MaybeScalar::is_high`] upon verification fixes this ambiguity.
    pub fn to_low(self) -> MaybeScalar {
        let choice = self.ct_gt(&Self::half_order());
        MaybeScalar::conditional_select(&self, &(-self), choice)
    }

    /// Parses a non-zero scalar in the range `[0, n)` from a given byte slice,
    /// which must be exactly [`SCALAR_BYTES`] long and must represent the scalar
    /// in big-endian format.
    pub fn from_slice(bytes: &[u8]) -> Result<Self, InvalidScalarBytes> {
        Scalar::try_from(bytes)
            .map(MaybeScalar::Valid)
            .or_else(|e| {
                if bool::from(bytes.ct_eq(&[0; SCALAR_BYTES])) {
                    Ok(MaybeScalar::Zero)
                } else {
                    Err(e)
                }
            })
    }

    /// Parses a `MaybeScalar` from a 66-byte hex string representation.
    pub fn from_hex(hex: &str) -> Result<Self, InvalidScalarString> {
        hex.parse()
    }

    /// Returns an option which is `None` if `self == MaybeScalar::Zero`,
    /// or a `Some(Scalar)` otherwise.
    pub fn into_option(self) -> Option<Scalar> {
        Option::from(self)
    }

    /// Converts the `MaybeScalar` into a `Result<Scalar, ZeroScalarError>`,
    /// returning `Ok(Scalar)` if the scalar is a valid non-zero number, or
    /// `Err(ZeroScalarError)` if `maybe_scalar == MaybeScalar::Zero`.
    pub fn not_zero(self) -> Result<Scalar, ZeroScalarError> {
        Scalar::try_from(self)
    }

    /// Coerces the `MaybeScalar` into a [`Scalar`]. Panics if `self == MaybeScalar::Zero`.
    pub fn unwrap(self) -> Scalar {
        match self {
            Valid(point) => point,
            Zero => panic!("called unwrap on MaybeScalar::Zero"),
        }
    }

    /// Multiplies the P-521 base point by this scalar. This is how
    /// public keys (points) are derived from private keys (scalars).
    ///
    /// If this scalar is [`MaybeScalar::Zero`], this method returns [`MaybePoint::Infinity`].
    pub fn base_point_mul(&self) -> MaybePoint {
        match self {
            Valid(scalar) => MaybePoint::Valid(scalar.base_point_mul()),
            Zero => MaybePoint::Infinity,
        }
    }

    /// Negates the scalar in constant-time if the given parity bit is a 1.
    pub fn negate_if(self, parity: subtle::Choice) -> MaybeScalar {
        MaybeScalar::conditional_select(&self, &(-self), parity)
    }
}

mod std_traits {
    use super::*;

    /// Debug output hashes the secret scalar rather than displaying it.
    impl std::fmt::Debug for Scalar {
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            use std::hash::Hasher as _;
            const DEBUG_HASH_TAG: &[u8] = &[
                0x66, 0xa6, 0x77, 0x1b, 0x9b, 0x6d, 0xae, 0xa1, 0xb2, 0xee, 0x4e, 0x07, 0x49, 0x4a,
                0xac, 0x87, 0xa9, 0xb8, 0x5b, 0x4b, 0x35, 0x02, 0xaa, 0x6d, 0x0f, 0x79, 0xcb, 0x63,
                0xe6, 0xf8, 0x66, 0x22,
            ]; // =SHA256(b"rust-secp256k1DEBUG");

            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            hasher.write(DEBUG_HASH_TAG);
            hasher.write(DEBUG_HASH_TAG);
            hasher.write(&self.serialize());
            let hash = hasher.finish();

            f.debug_tuple(stringify!(Scalar))
                .field(&format_args!("#{:016x}", hash))
                .finish()
        }
    }

    /// Reimplemented manually, because [`p521::NonZeroScalar`] doesn't implement
    /// `PartialEq`.

    impl PartialEq for Scalar {
        fn eq(&self, rhs: &Self) -> bool {
            self.inner.ct_eq(&rhs.inner).into()
        }
    }

    impl Eq for Scalar {}

    impl Default for MaybeScalar {
        /// Returns [`MaybeScalar::Zero`].
        fn default() -> Self {
            MaybeScalar::Zero
        }
    }
}

#[cfg(feature = "num-traits")]
mod num_traits_impls {
    use super::*;

    impl num_traits::One for Scalar {
        fn one() -> Self {
            Scalar::one()
        }
        fn is_one(&self) -> bool {
            *self == Scalar::one()
        }
    }

    impl num_traits::One for MaybeScalar {
        fn one() -> Self {
            MaybeScalar::one()
        }
        fn is_one(&self) -> bool {
            *self == MaybeScalar::one()
        }
    }

    impl num_traits::Zero for MaybeScalar {
        fn zero() -> Self {
            Zero
        }
        fn is_zero(&self) -> bool {
            self == &Zero
        }
    }

    impl num_traits::Inv for Scalar {
        type Output = Scalar;
        fn inv(self) -> Self::Output {
            self.invert()
        }
    }

    impl num_traits::Bounded for Scalar {
        fn min_value() -> Self {
            Scalar::one()
        }
        fn max_value() -> Self {
            Scalar::max()
        }
    }

    impl num_traits::Bounded for MaybeScalar {
        fn min_value() -> Self {
            Zero
        }
        fn max_value() -> Self {
            MaybeScalar::max()
        }
    }
}

mod conversions {
    use super::*;

    mod std_conversions {
        use super::*;

        impl From<MaybeScalar> for Option<Scalar> {
            /// Converts [`MaybeScalar::Zero`] into `None` and a valid [`Scalar`] into `Some`.
            fn from(maybe_scalar: MaybeScalar) -> Self {
                match maybe_scalar {
                    Valid(scalar) => Some(scalar),
                    Zero => None,
                }
            }
        }

        /// Converts any unsigned integer number into a `Scalar`.
        /// Returns [`ZeroScalarError`] if the integer is zero.
        impl TryFrom<u128> for Scalar {
            type Error = ZeroScalarError;
            fn try_from(value: u128) -> Result<Self, Self::Error> {
                MaybeScalar::from(value).not_zero()
            }
        }
    }

    mod internal_conversions {
        use super::*;

        impl From<Scalar> for MaybeScalar {
            /// Converts the scalar into a [`MaybeScalar::Valid`] instance.
            fn from(scalar: Scalar) -> Self {
                MaybeScalar::Valid(scalar)
            }
        }

        impl TryFrom<MaybeScalar> for Scalar {
            type Error = ZeroScalarError;

            /// Converts the `MaybeScalar` into a `Result<Scalar, ZeroScalarError>`,
            /// returning `Ok(Scalar)` if the scalar is a valid non-zero number,
            /// or `Err(ZeroScalarError)` if `maybe_scalar == MaybeScalar::Zero`.
            fn try_from(maybe_scalar: MaybeScalar) -> Result<Self, Self::Error> {
                match maybe_scalar {
                    Valid(scalar) => Ok(scalar),
                    Zero => Err(ZeroScalarError),
                }
            }
        }
    }

    mod p521_conversions {
        use super::*;

        mod non_zero_scalar {
            use super::*;

            impl From<p521::NonZeroScalar> for Scalar {
                fn from(nz_scalar: p521::NonZeroScalar) -> Self {
                    return Scalar { inner: nz_scalar };
                }
            }

            impl From<p521::NonZeroScalar> for MaybeScalar {
                fn from(nz_scalar: p521::NonZeroScalar) -> Self {
                    MaybeScalar::Valid(Scalar::from(nz_scalar))
                }
            }

            impl From<Scalar> for p521::NonZeroScalar {
                fn from(scalar: Scalar) -> Self {
                    return scalar.inner;
                }
            }

            impl TryFrom<MaybeScalar> for p521::NonZeroScalar {
                type Error = ZeroScalarError;
                fn try_from(maybe_scalar: MaybeScalar) -> Result<Self, Self::Error> {
                    Ok(p521::NonZeroScalar::from(maybe_scalar.not_zero()?))
                }
            }
        }

        mod scalar {
            use super::*;

            impl TryFrom<p521::Scalar> for Scalar {
                type Error = ZeroScalarError;
                fn try_from(scalar: p521::Scalar) -> Result<Self, Self::Error> {
                    MaybeScalar::from(scalar).not_zero()
                }
            }

            impl From<p521::Scalar> for MaybeScalar {
                fn from(scalar: p521::Scalar) -> Self {
                    return {
                        let ct_opt = p521::NonZeroScalar::from_uint(scalar.into());
                        match Option::<p521::NonZeroScalar>::from(ct_opt) {
                            Some(inner) => MaybeScalar::from(inner),
                            None => MaybeScalar::Zero,
                        }
                    };
                }
            }

            impl From<Scalar> for p521::Scalar {
                fn from(scalar: Scalar) -> Self {
                    p521::NonZeroScalar::from(scalar).as_ref().clone()
                }
            }

            impl From<MaybeScalar> for p521::Scalar {
                fn from(maybe_scalar: MaybeScalar) -> Self {
                    match maybe_scalar {
                        MaybeScalar::Zero => p521::Scalar::ZERO,
                        MaybeScalar::Valid(scalar) => p521::Scalar::from(scalar),
                    }
                }
            }
        }

        mod secret_key {
            use super::*;

            impl From<p521::SecretKey> for Scalar {
                fn from(seckey: p521::SecretKey) -> Self {
                    Scalar::from(p521::NonZeroScalar::from(seckey))
                }
            }

            impl From<p521::SecretKey> for MaybeScalar {
                fn from(seckey: p521::SecretKey) -> Self {
                    MaybeScalar::Valid(Scalar::from(seckey))
                }
            }

            impl From<Scalar> for p521::SecretKey {
                fn from(scalar: Scalar) -> Self {
                    p521::SecretKey::from(p521::NonZeroScalar::from(scalar))
                }
            }

            impl TryFrom<MaybeScalar> for p521::SecretKey {
                type Error = ZeroScalarError;
                fn try_from(maybe_scalar: MaybeScalar) -> Result<Self, Self::Error> {
                    Ok(p521::SecretKey::from(maybe_scalar.not_zero()?))
                }
            }
        }
    }
}

pub(crate) const SCALAR_ZERO_STR: &str = match std::str::from_utf8(&[b'0'; 2 * SCALAR_BYTES]) {
    Ok(zeros) => zeros,
    Err(_) => unreachable!(),
};

mod encodings {
    use super::*;

    impl std::fmt::LowerHex for Scalar {
        /// Formats the scalar as a hex string in lower case.
        ///
        /// # Warning
        ///
        /// This method may expose private data if the scalar represents a secret key.
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            let mut buffer = [0; 2 * SCALAR_BYTES];
            let encoded = base16ct::lower::encode_str(&self.serialize(), &mut buffer).unwrap();
            f.write_str(encoded)
        }
    }

    impl std::fmt::UpperHex for Scalar {
        /// Formats the scalar as a hex string in upper case.
        ///
        /// # Warning
        ///
        /// This method may expose private data if the scalar represents a secret key.
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            let mut buffer = [0; 2 * SCALAR_BYTES];
            let encoded = base16ct::upper::encode_str(&self.serialize(), &mut buffer).unwrap();
            f.write_str(encoded)
        }
    }

    impl std::fmt::LowerHex for MaybeScalar {
        /// Formats the scalar as a hex string in lower case.
        ///
        /// # Warning
        ///
        /// This method may expose private data if the scalar represents a secret key.
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            match self {
                Valid(scalar) => scalar.fmt(f),
                Zero => f.write_str(SCALAR_ZERO_STR),
            }
        }
    }

    impl std::fmt::UpperHex for MaybeScalar {
        /// Formats the scalar as a hex string in upper case.
        ///
        /// # Warning
        ///
        /// This method may expose private data if the scalar represents a secret key.
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            match self {
                Valid(scalar) => scalar.fmt(f),
                Zero => f.write_str(SCALAR_ZERO_STR),
            }
        }
    }

    impl std::str::FromStr for Scalar {
        type Err = InvalidScalarString;

        /// Parses a `Scalar` from the hex encoding of [`SCALAR_BYTES`] bytes.
        fn from_str(s: &str) -> Result<Self, Self::Err> {
            let inner = s.parse().map_err(|_| InvalidScalarString)?;
            Ok(Scalar { inner })
        }
    }

    impl std::str::FromStr for MaybeScalar {
        type Err = InvalidScalarString;

        /// Parses a scalar from the hex encoding of [`SCALAR_BYTES`] bytes.
        ///
        /// If the string is the hex encoding of [`SCALAR_BYTES`] zero bytes,
        /// this will return [`MaybeScalar::Zero`].
        fn from_str(s: &str) -> Result<Self, Self::Err> {
            // Make sure this comparison is executed in constant time to avoid
            // leaking information about secret scalars during deserialization.
            if bool::from(s.as_bytes().ct_eq(SCALAR_ZERO_STR.as_bytes())) {
                return Ok(MaybeScalar::Zero);
            }

            let scalar = Scalar::from_str(s)?;
            Ok(Valid(scalar))
        }
    }

    impl TryFrom<&[u8]> for Scalar {
        type Error = InvalidScalarBytes;
        /// Attempts to parse a [`SCALAR_BYTES`]-long slice as a scalar in the
        /// range `[1, n)` in constant time, where `n` is the curve order.
        ///
        /// Returns [`InvalidScalarBytes`] if the integer represented by the bytes
        /// is greater than or equal to the curve order, or if the bytes are all zero.
        ///
        /// Fails if `bytes.len() != SCALAR_BYTES`.
        fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
            Self::from_slice(bytes)
        }
    }

    impl TryFrom<&[u8]> for MaybeScalar {
        type Error = InvalidScalarBytes;

        /// Attempts to parse a [`SCALAR_BYTES`]-long slice as a scalar in the
        /// range `[0, n)` in constant time, where `n` is the curve order. Timing
        /// information may be leaked if `bytes` is all zeros or not the right length.
        ///
        /// Returns [`InvalidScalarBytes`] if the integer represented by the bytes
        /// is greater than or equal to the curve order, or if
        /// `bytes.len() != SCALAR_BYTES`.
        fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
            Self::from_slice(bytes)
        }
    }

    impl TryFrom<&[u8; SCALAR_BYTES]> for MaybeScalar {
        type Error = InvalidScalarBytes;

        /// Attempts to parse a [`SCALAR_BYTES`]-long array as a scalar in the range `[0, n)`
        /// in constant time, where `n` is the curve order. Timing information
        /// may be leaked if `bytes` is the zero array, but then that's not a
        /// very secret value, is it?
        ///
        /// Returns [`InvalidScalarBytes`] if the integer represented by the bytes
        /// is greater than or equal to the curve order.
        fn try_from(bytes: &[u8; SCALAR_BYTES]) -> Result<Self, Self::Error> {
            Self::from_slice(bytes as &[u8])
        }
    }

    impl TryFrom<&[u8; SCALAR_BYTES]> for Scalar {
        type Error = InvalidScalarBytes;

        /// Attempts to parse a [`SCALAR_BYTES`]-long array as a scalar in the range `[1, n)`
        /// in constant time, where `n` is the curve order.
        ///
        /// Returns [`InvalidScalarBytes`] if the integer represented by the bytes
        /// is greater than or equal to the curve order, or if the bytes are all zero.
        fn try_from(bytes: &[u8; SCALAR_BYTES]) -> Result<Self, Self::Error> {
            Self::from_slice(bytes as &[u8])
        }
    }

    impl TryFrom<[u8; SCALAR_BYTES]> for MaybeScalar {
        type Error = InvalidScalarBytes;

        /// Attempts to parse a [`SCALAR_BYTES`]-long array as a scalar in the range `[0, n)`
        /// in constant time, where `n` is the curve order.
        ///
        /// Returns [`InvalidScalarBytes`] if the integer represented by the bytes
        /// is greater than or equal to the curve order.
        fn try_from(bytes: [u8; SCALAR_BYTES]) -> Result<Self, Self::Error> {
            Self::from_slice(&bytes)
        }
    }

    impl TryFrom<[u8; SCALAR_BYTES]> for Scalar {
        type Error = InvalidScalarBytes;

        /// Attempts to parse a [`SCALAR_BYTES`]-long array as a scalar in the range `[1, n)`
        /// in constant time, where `n` is the curve order.
        ///
        /// Returns [`InvalidScalarBytes`] if the integer represented by the bytes
        /// is greater than or equal to the curve order, or if the bytes are all zero.
        fn try_from(bytes: [u8; SCALAR_BYTES]) -> Result<Self, Self::Error> {
            Self::from_slice(&bytes)
        }
    }

    impl From<Scalar> for [u8; SCALAR_BYTES] {
        /// Serializes the scalar to a big-endian byte array representation.
        fn from(scalar: Scalar) -> Self {
            scalar.serialize()
        }
    }

    impl From<MaybeScalar> for [u8; SCALAR_BYTES] {
        /// Serializes the scalar to a big-endian byte array representation.
        fn from(maybe_scalar: MaybeScalar) -> Self {
            maybe_scalar.serialize()
        }
    }

    impl TryFrom<p521::FieldBytes> for Scalar {
        type Error = InvalidScalarBytes;

        /// Attempts to parse a 32-byte array as a scalar in the range `[1, n)`
        /// in constant time, where `n` is the curve order.
        ///
        /// Returns [`InvalidScalarBytes`] if the integer represented by the bytes
        /// is greater than or equal to the curve order.
        fn try_from(bytes: p521::FieldBytes) -> Result<Self, Self::Error> {
            Self::from_slice(&bytes)
        }
    }

    impl TryFrom<p521::FieldBytes> for MaybeScalar {
        type Error = InvalidScalarBytes;

        /// Attempts to parse a 32-byte array as a scalar in the range `[0, n)`
        /// in constant time, where `n` is the curve order.
        ///
        /// Returns [`InvalidScalarBytes`] if the integer represented by the bytes
        /// is greater than or equal to the curve order.
        fn try_from(bytes: p521::FieldBytes) -> Result<Self, Self::Error> {
            Self::from_slice(&bytes)
        }
    }
}

mod subtle_traits {
    use super::*;

    impl ConditionallySelectable for Scalar {
        /// Conditionally selects one of two scalars in constant time. No timing
        /// information about the value of either scalar will be leaked.
        #[inline]
        fn conditional_select(&a: &Self, &b: &Self, choice: subtle::Choice) -> Self {
            return {
                let mut inner = a.inner;
                inner.conditional_assign(&b.inner, choice);
                Scalar::from(inner)
            };
        }
    }

    impl ConditionallySelectable for MaybeScalar {
        /// Conditionally selects one of two scalars in constant time. The exception is if
        /// either `a` or `b` are [`MaybeScalar::Zero`], in which case timing information
        /// about this fact may be leaked. No timing information about the value
        /// of a non-zero scalar will be leaked.
        fn conditional_select(&a: &Self, &b: &Self, choice: subtle::Choice) -> Self {
            return {
                let a_inner = a
                    .into_option()
                    .map(|scalar| scalar.inner.as_ref().clone())
                    .unwrap_or(p521::Scalar::ZERO);
                let b_inner = b
                    .into_option()
                    .map(|scalar| scalar.inner.as_ref().clone())
                    .unwrap_or(p521::Scalar::ZERO);

                let inner_scalar = p521::Scalar::conditional_select(&a_inner, &b_inner, choice);

                Option::<p521::NonZeroScalar>::from(p521::NonZeroScalar::new(inner_scalar))
                    .map(MaybeScalar::from)
                    .unwrap_or(MaybeScalar::Zero)
            };
        }
    }

    impl ConstantTimeEq for Scalar {
        /// Compares this scalar against another in constant time.
        /// Returns `subtle::Choice::from(1)` if and only if the
        /// two scalars represent the same integer.
        #[inline]
        fn ct_eq(&self, other: &Self) -> subtle::Choice {
            self.serialize().ct_eq(&other.serialize())
        }
    }

    impl ConstantTimeEq for MaybeScalar {
        /// Compares this scalar against another in constant time.
        /// Returns `subtle::Choice::from(1)` if and only if the
        /// two scalars represent the same integer.
        #[inline]
        fn ct_eq(&self, other: &Self) -> subtle::Choice {
            self.serialize().ct_eq(&other.serialize())
        }
    }

    impl ConstantTimeGreater for Scalar {
        /// Compares this scalar against another in constant time.
        /// Returns `subtle::Choice::from(1)` if `self` is strictly
        /// lexicographically greater than `other`.
        #[inline]
        fn ct_gt(&self, other: &Self) -> subtle::Choice {
            ct_slice_lex_cmp(&self.serialize(), &other.serialize())
                .ct_eq(&std::cmp::Ordering::Greater)
        }
    }

    impl ConstantTimeGreater for MaybeScalar {
        /// Compares this scalar against another in constant time.
        /// Returns `subtle::Choice::from(1)` if `self` is strictly
        /// lexicographically greater than `other`.
        #[inline]
        fn ct_gt(&self, other: &Self) -> subtle::Choice {
            ct_slice_lex_cmp(&self.serialize(), &other.serialize())
                .ct_eq(&std::cmp::Ordering::Greater)
        }
    }

    impl subtle::ConstantTimeLess for Scalar {}
    impl subtle::ConstantTimeLess for MaybeScalar {}
}

/// This implementation allows iterators of [`Scalar`] or [`MaybeScalar`]
/// to be summed with [`Iterator::sum`].
///
/// Here the type `S` may be either [`Scalar`] or [`MaybeScalar`], or
/// any other type which can be summed with a [`MaybeScalar`].
///
/// ```
/// use secp::{Scalar, MaybeScalar};
///
/// let scalars = [
///   Scalar::one(),
///   Scalar::one(),
///   Scalar::one(),
/// ];
/// let expected = "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003"
///     .parse::<MaybeScalar>()
///     .unwrap();
///
/// assert_eq!(scalars.into_iter().sum::<MaybeScalar>(), expected);
/// assert_eq!(
///     scalars
///         .into_iter()
///         .map(MaybeScalar::Valid)
///         .sum::<MaybeScalar>(),
///     expected
/// );
/// ```
impl<S> std::iter::Sum<S> for MaybeScalar
where
    MaybeScalar: std::ops::Add<S, Output = MaybeScalar>,
{
    fn sum<I: Iterator<Item = S>>(iter: I) -> Self {
        let mut sum = MaybeScalar::Zero;
        for scalar in iter {
            sum = sum + scalar;
        }
        sum
    }
}

/// This implementation allows iterators of [`Scalar`]
/// to be multiplied together with [`Iterator::product`].
///
/// Since all scalars in the iterator are guaranteed to
/// be non-zero, the resulting product is also guaranteed
/// to be non-zero.
///
/// ```
/// use secp::Scalar;
///
/// let scalars = [
///   Scalar::two(),
///   Scalar::two(),
///   Scalar::two(),
/// ];
/// let expected = "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008"
///     .parse::<Scalar>()
///     .unwrap();
///
/// assert_eq!(scalars.into_iter().product::<Scalar>(), expected);
/// ```
///
/// Returns `Scalar::one()` if the iterator is empty.
impl std::iter::Product<Scalar> for Scalar {
    fn product<I: Iterator<Item = Scalar>>(iter: I) -> Self {
        let mut product = Scalar::one();
        for scalar in iter {
            product = product * scalar;
        }
        product
    }
}

/// This implementation allows iterators of [`Scalar`] or [`MaybeScalar`]
/// to be multiplied together with [`Iterator::product`].
///
/// Here the type `S` may be either [`Scalar`] or [`MaybeScalar`], or
/// any other type which can be multiplied with a [`MaybeScalar`].
///
/// ```
/// use secp::{Scalar, MaybeScalar};
///
/// let scalars = [
///   Scalar::two(),
///   Scalar::two(),
///   Scalar::two(),
/// ];
/// let expected = "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008"
///     .parse::<MaybeScalar>()
///     .unwrap();
///
/// assert_eq!(scalars.into_iter().product::<MaybeScalar>(), expected);
/// assert_eq!(
///     scalars
///         .into_iter()
///         .map(MaybeScalar::Valid)
///         .product::<MaybeScalar>(),
///     expected
/// );
/// ```
///
/// Returns `MaybeScalar::one()` if the iterator is empty.
impl<S> std::iter::Product<S> for MaybeScalar
where
    MaybeScalar: std::ops::Mul<S, Output = MaybeScalar>,
{
    fn product<I: Iterator<Item = S>>(iter: I) -> Self {
        let mut product = MaybeScalar::one();
        for scalar in iter {
            product = product * scalar;
        }
        product
    }
}
