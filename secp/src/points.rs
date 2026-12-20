use once_cell::sync::Lazy;
use subtle::ConditionallySelectable;

use super::errors::{InfinityPointError, InvalidPointBytes, InvalidPointString};

use subtle::ConstantTimeEq as _;

use p521::elliptic_curve::point::AffineCoordinates as _;

use p521::elliptic_curve::sec1::ToSec1Point as _;

use crate::backend::GENERATOR_POINT_BYTES;
pub use crate::backend::{COMPRESSED_POINT_BYTES, UNCOMPRESSED_POINT_BYTES};

static GENERATOR_POINT: Lazy<Point> =
    Lazy::new(|| Point::try_from(&GENERATOR_POINT_BYTES).unwrap());

/// This struct type represents the P-521 generator point, and can be
/// used for scalar-point multiplication.
///
/// ```
/// use secp::{G, Scalar};
///
/// let privkey = Scalar::two();
/// assert_eq!(privkey * G, privkey.base_point_mul());
/// ```
///
/// `G` dereferences as [`Point`], allowing reuse of `Point` methods and traits.
///
/// ```
/// use secp::{G, Point};
/// assert_eq!(Point::from_slice(&G.serialize()).unwrap(), *G);
/// assert_eq!(G.serialize_uncompressed().len(), 133);
/// ```
#[derive(Debug, Default)]
pub struct G;

impl std::ops::Deref for G {
    type Target = Point;
    fn deref(&self) -> &Self::Target {
        &GENERATOR_POINT
    }
}

/// Represents a valid non-infinity point on the P-521 curve.
/// Internally this wraps [`p521::PublicKey`].
///
/// `Point` supports constant time arithmetic operations using addition,
/// subtraction, negation, and multiplication with other types in this crate.
///
/// Curve arithmetic is performed using traits from [`std::ops`].
#[derive(Clone, Copy, PartialEq, Eq)]

pub struct Point {
    pub(crate) inner: p521::PublicKey,
}

impl Point {
    /// Returns the P-521 generator base point `G`.
    pub fn generator() -> Point {
        *GENERATOR_POINT
    }

    /// Serializes the point into uncompressed DER encoding. This consists of a static tag
    /// byte `0x04`, followed by the point's  X-coordinate and Y-coordinate encoded sequentially
    /// (X then Y) as big-endian integers.
    ///
    /// The result is [`UNCOMPRESSED_POINT_BYTES`] long.
    pub fn serialize_uncompressed(&self) -> [u8; UNCOMPRESSED_POINT_BYTES] {
        return {
            let encoded_point = self.inner.to_sec1_point(false);
            <[u8; UNCOMPRESSED_POINT_BYTES]>::try_from(encoded_point.as_bytes()).unwrap()
        };
    }

    /// Parses a non-infinity point from a given byte slice, which can be either
    /// [`COMPRESSED_POINT_BYTES`] or [`UNCOMPRESSED_POINT_BYTES`] long, depending
    /// on whether it represents a compressed or uncompressed point.
    pub fn from_slice(bytes: &[u8]) -> Result<Self, InvalidPointBytes> {
        Self::try_from(bytes)
    }

    /// Parses a non-infinity point from a given hex string, which can be
    /// in compressed or uncompressed format.
    pub fn from_hex(hex: &str) -> Result<Self, InvalidPointString> {
        let mut bytes = [0; UNCOMPRESSED_POINT_BYTES];
        let slice = base16ct::mixed::decode(hex, &mut bytes).map_err(|_| InvalidPointString)?;
        Point::try_from(slice).map_err(|_| InvalidPointString)
    }

    /// Returns `subtle::Choice::from(0)` if the point's Y-coordinate is even, or
    /// `subtle::Choice::from(1)` if the Y-coordinate is odd.
    pub fn parity(&self) -> subtle::Choice {
        return self.inner.as_affine().y_is_odd();
    }

    /// Returns `true` if the point's Y-coordinate is even, or `false` if the Y-coordinate is odd.
    pub fn has_even_y(&self) -> bool {
        bool::from(!self.parity())
    }

    /// Returns `true` if the point's Y-coordinate is odd, or `false` if the Y-coordinate is even.
    pub fn has_odd_y(&self) -> bool {
        bool::from(self.parity())
    }

    /// Returns a point with the same X-coordinate but with the Y-coordinate's parity set
    /// to the given parity, with `subtle::Choice::from(1)` indicating odd parity and
    /// `subtle::Choice::from(0)` indicating even parity.
    pub fn with_parity(self, parity: subtle::Choice) -> Self {
        let inner = {
            let mut affine = self.inner.as_affine().clone();
            let should_negate = affine.y_is_odd() ^ parity;
            affine.conditional_assign(&(-affine), should_negate);
            p521::PublicKey::from_affine(affine).unwrap()
        };

        Point::from(inner)
    }

    /// Returns a new point with the Y-coordinate coerced flipped to be even.
    pub fn to_even_y(self) -> Self {
        self.with_parity(subtle::Choice::from(0))
    }

    /// Returns a new point with the Y-coordinate coerced flipped to be odd.
    pub fn to_odd_y(self) -> Self {
        self.with_parity(subtle::Choice::from(1))
    }

    /// Parses a point from a BIP340 X-only public-key hex serialization.
    ///
    /// Every possible non-zero X-coordinate on the P-521 curve has exactly
    /// two corresponding Y-coordinates: one even, and one odd. This function computes
    /// the point for which the X-coordinate is represented by `x_bytes_hex`, and the
    /// Y-coordinate is even.
    pub fn lift_x_hex(x_bytes_hex: &str) -> Result<Point, InvalidPointString> {
        return {
            // Decode into a buffer sized for the active backend.
            let mut x_bytes = [0u8; crate::SCALAR_BYTES];

            base16ct::mixed::decode(x_bytes_hex, &mut x_bytes).map_err(|_| InvalidPointString)?;

            Point::lift_x(&x_bytes).map_err(|_| InvalidPointString)
        };
    }

    /// Aggregate an iterator of points together by simple summation.
    /// The iterator item type `T` can be any type that borrows as a
    /// `Point`, including `Point` itself, or `&Point`.
    ///
    pub fn sum<T>(points: impl IntoIterator<Item = T>) -> MaybePoint
    where
        T: std::borrow::Borrow<Point>,
    {
        return {
            let affine = points
                .into_iter()
                .map(|p| p.borrow().inner.to_projective())
                .sum::<p521::ProjectivePoint>()
                .to_affine();

            p521::PublicKey::try_from(affine)
                .map(MaybePoint::from)
                .unwrap_or(MaybePoint::Infinity)
        };
    }

    /// Negates the point in constant-time if the given parity bit is a 1.
    pub fn negate_if(self, parity: subtle::Choice) -> Point {
        Point::conditional_select(&self, &(-self), parity)
    }
}

/// This type is effectively the same as [`Point`], except it can also
/// represent the point at infinity, exposed as [`MaybePoint::Infinity`].
/// This is the special 'zero-point', or 'identity element' on the curve
/// for which `MaybePoint::Infinity + X = X`  and
/// `MaybePoint::Infinity * X = MaybePoint::Infinity` for any other point `X`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MaybePoint {
    /// Represents the point at infinity, for which `MaybePoint::Infinity + X = X`
    /// and `MaybePoint::Infinity * X = MaybePoint::Infinity` for any other point `X`.
    Infinity,

    /// Represents a valid non-infinity curve point.
    Valid(Point),
}

use MaybePoint::*;

impl MaybePoint {
    /// Serializes the point into uncompressed DER encoding. This consists of a static tag
    /// byte `0x04`, followed by the point's  X-coordinate and Y-coordinate encoded sequentially
    /// (X then Y) as big-endian integers.
    ///
    /// If `self == MaybePoint::Infinity`, this returns [`UNCOMPRESSED_POINT_BYTES`]
    /// zero bytes.
    pub fn serialize_uncompressed(&self) -> [u8; UNCOMPRESSED_POINT_BYTES] {
        match self {
            Valid(point) => point.serialize_uncompressed(),
            Infinity => [0; UNCOMPRESSED_POINT_BYTES],
        }
    }

    /// Parses a point from a given byte slice, which can be either
    /// [`COMPRESSED_POINT_BYTES`] or [`UNCOMPRESSED_POINT_BYTES`] long, depending
    /// on whether it represents a compressed or uncompressed point.
    pub fn from_slice(bytes: &[u8]) -> Result<Self, InvalidPointBytes> {
        Self::try_from(bytes)
    }

    /// Parses a point from a given hex string, which can be in compressed
    /// or uncompressed format.
    ///
    /// Returns [`MaybePoint::Infinity`] if the input is the hex encoding of
    /// [`COMPRESSED_POINT_BYTES`] or [`UNCOMPRESSED_POINT_BYTES`] zero bytes.
    pub fn from_hex(hex: &str) -> Result<Self, InvalidPointString> {
        let is_compressed_inf = hex
            .as_bytes()
            .ct_eq(POINT_INFINITY_COMPRESSED_STR.as_bytes());
        let is_uncompressed_inf = hex
            .as_bytes()
            .ct_eq(POINT_INFINITY_UNCOMPRESSED_STR.as_bytes());

        // On P-521 the packed zeros are a finite point; see `TryFrom<&[u8]>`.

        let is_compressed_inf = {
            let _ = is_compressed_inf;
            subtle::Choice::from(0)
        };
        if bool::from(is_compressed_inf | is_uncompressed_inf) {
            return Ok(MaybePoint::Infinity);
        }

        Ok(MaybePoint::Valid(Point::from_hex(hex)?))
    }

    /// Returns `subtle::Choice::from(0)` if the point's Y-coordinate is even or infinity.
    /// Returns `subtle::Choice::from(1)` if the Y-coordinate is odd.
    pub fn parity(&self) -> subtle::Choice {
        match self {
            Infinity => subtle::Choice::from(0),
            Valid(p) => p.parity(),
        }
    }

    /// Returns `true` if the point's Y-coordinate is even, or `false` if the Y-coordinate is odd.
    /// Also returns true if the point is [`Infinity`].
    pub fn has_even_y(&self) -> bool {
        bool::from(!self.parity())
    }

    /// Returns `true` if the point's Y-coordinate is odd, or `false` if the Y-coordinate is even.
    /// Returns false if the point is [`Infinity`].
    pub fn has_odd_y(&self) -> bool {
        bool::from(self.parity())
    }

    /// Returns a point with the same X-coordinate but with the Y-coordinate's parity set
    /// to the given parity, with `subtle::Choice::from(1)` indicating odd parity and
    /// `subtle::Choice::from(0)` indicating even parity.
    ///
    /// The [`Infinity`] point is returned unchanged.
    pub fn with_parity(self, parity: subtle::Choice) -> Self {
        match self {
            Infinity => self,
            Valid(p) => Valid(p.with_parity(parity)),
        }
    }

    /// Returns a new point with the Y-coordinate coerced flipped to be even.
    /// The [`Infinity`] point is returned unchanged.
    pub fn to_even_y(self) -> Self {
        self.with_parity(subtle::Choice::from(0))
    }

    /// Returns a new point with the Y-coordinate coerced flipped to be odd.
    /// The [`Infinity`] point is returned unchanged.
    pub fn to_odd_y(self) -> Self {
        self.with_parity(subtle::Choice::from(1))
    }

    /// Aggregate an iterator of points together by simple summation.
    /// The iterator item type `T` can be any type that borrows as a
    /// [`MaybePoint`], including `MaybePoint` itself, or `&MaybePoint`.
    ///
    pub fn sum<T>(maybe_points: impl IntoIterator<Item = T>) -> MaybePoint
    where
        T: std::borrow::Borrow<MaybePoint>,
    {
        let points_vec: Vec<Point> = maybe_points
            .into_iter()
            .filter_map(|maybe_point| maybe_point.borrow().into_option()) // filter out points at infinity
            .collect();
        Point::sum(points_vec)
    }

    /// Returns an option which is `None` if `self == MaybePoint::Infinity`,
    /// or a `Some(Point)` otherwise.
    pub fn into_option(self) -> Option<Point> {
        Option::from(self)
    }

    /// Returns `Ok(Point)` if the `MaybePoint` is a valid point or `Err(InfinityPointError)`
    /// if `self == MaybePoint::Infinity`.
    ///
    /// Also see `impl TryFrom<MaybePoint> for Point`.
    pub fn not_inf(self) -> Result<Point, InfinityPointError> {
        Point::try_from(self)
    }

    /// Coerces the `MaybePoint` into a valid [`Point`]. Panics if `self == MaybePoint::Infinity`.
    pub fn unwrap(self) -> Point {
        match self {
            Valid(point) => point,
            Infinity => panic!("called unwrap on MaybePoint::Infinity"),
        }
    }

    /// Returns true if `self == MaybePoint::Infinity`.
    pub fn is_infinity(&self) -> bool {
        self == &Infinity
    }

    /// Negates the point in constant-time if the given parity bit is a 1.
    pub fn negate_if(self, parity: subtle::Choice) -> MaybePoint {
        MaybePoint::conditional_select(&self, &(-self), parity)
    }
}

mod std_traits {
    use super::*;

    /// Need to implement this manually because [`p521::PublicKey`] does not implement `Hash`.
    impl std::hash::Hash for Point {
        fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
            self.serialize().hash(state);
        }
    }

    impl std::fmt::Debug for Point {
        /// Formats the point into a string like `"Point(025fa83ed...)"`.
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            write!(f, "Point({:x})", self)
        }
    }

    impl Default for MaybePoint {
        /// Returns the point at infinity, which acts as an
        /// identity element in the additive curve group.
        fn default() -> Self {
            MaybePoint::Infinity
        }
    }

    mod pubkey_ord {
        use super::*;

        impl Ord for Point {
            fn cmp(&self, other: &Self) -> std::cmp::Ordering {
                // The `p521` crate implements `Ord` based on uncompressed encoding.
                // To match BIP327, we must sort keys based on their compressed encoding.
                self.inner
                    .to_sec1_point(true)
                    .cmp(&other.inner.to_sec1_point(true))
            }
        }

        impl PartialOrd for Point {
            fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
                Some(self.cmp(other))
            }
        }
    }
}

mod conversions {
    use super::*;

    mod as_ref_conversions {
        use super::*;

        impl AsRef<p521::PublicKey> for Point {
            fn as_ref(&self) -> &p521::PublicKey {
                &self.inner
            }
        }
    }

    mod internal_conversions {
        use super::*;

        impl From<MaybePoint> for Option<Point> {
            /// Converts the `MaybePoint` into an `Option`, returning `None` if
            /// `maybe_point == MaybePoint::Infinity` or `Some(p)` if
            /// `maybe_point == MaybePoint::Valid(p)`.
            fn from(maybe_point: MaybePoint) -> Self {
                match maybe_point {
                    Valid(point) => Some(point),
                    Infinity => None,
                }
            }
        }

        impl From<Point> for MaybePoint {
            /// Converts the point into a [`MaybePoint::Valid`] instance.
            fn from(point: Point) -> MaybePoint {
                MaybePoint::Valid(point)
            }
        }

        impl TryFrom<MaybePoint> for Point {
            type Error = InfinityPointError;

            /// Converts the `MaybePoint` into a `Result<Point, InfinityPointError>`,
            /// returning `Ok(Point)` if the point is a valid non-infinity point,
            /// or `Err(InfinityPointError)` if `maybe_point == MaybePoint::Infinity`.
            fn try_from(maybe_point: MaybePoint) -> Result<Self, Self::Error> {
                match maybe_point {
                    Valid(point) => Ok(point),
                    Infinity => Err(InfinityPointError),
                }
            }
        }
    }

    mod p521_conversions {
        use super::*;

        mod public_key {
            use super::*;

            impl From<p521::PublicKey> for Point {
                fn from(pubkey: p521::PublicKey) -> Self {
                    let inner = pubkey;

                    Point { inner }
                }
            }

            impl From<p521::PublicKey> for MaybePoint {
                fn from(pubkey: p521::PublicKey) -> Self {
                    MaybePoint::Valid(Point::from(pubkey))
                }
            }

            impl From<Point> for p521::PublicKey {
                fn from(point: Point) -> Self {
                    return point.inner;
                }
            }

            impl TryFrom<MaybePoint> for p521::PublicKey {
                type Error = InfinityPointError;

                fn try_from(maybe_point: MaybePoint) -> Result<Self, Self::Error> {
                    Ok(p521::PublicKey::from(maybe_point.not_inf()?))
                }
            }
        }

        mod encoded_point {
            use super::*;

            impl TryFrom<p521::Sec1Point> for Point {
                type Error = InvalidPointBytes;
                fn try_from(encoded_point: p521::Sec1Point) -> Result<Self, Self::Error> {
                    Self::from_slice(encoded_point.as_bytes())
                }
            }

            impl TryFrom<p521::Sec1Point> for MaybePoint {
                type Error = InvalidPointBytes;
                fn try_from(encoded_point: p521::Sec1Point) -> Result<Self, Self::Error> {
                    if encoded_point.is_identity() {
                        return Ok(MaybePoint::Infinity);
                    }
                    Self::from_slice(encoded_point.as_bytes())
                }
            }

            impl From<Point> for p521::Sec1Point {
                fn from(point: Point) -> Self {
                    p521::Sec1Point::from(MaybePoint::Valid(point))
                }
            }

            impl From<MaybePoint> for p521::Sec1Point {
                /// Encodes a valid point uncompressed, and infinity as the SEC1
                /// identity.
                fn from(maybe_point: MaybePoint) -> Self {
                    match maybe_point {
                        Valid(point) => {
                            p521::Sec1Point::from_bytes(point.serialize_uncompressed()).unwrap()
                        }
                        Infinity => p521::Sec1Point::identity(),
                    }
                }
            }
        }

        mod affine_point {
            use super::*;

            impl TryFrom<p521::AffinePoint> for Point {
                type Error = InfinityPointError;
                fn try_from(affine_point: p521::AffinePoint) -> Result<Self, Self::Error> {
                    MaybePoint::from(affine_point).not_inf()
                }
            }

            impl From<p521::AffinePoint> for MaybePoint {
                fn from(affine_point: p521::AffinePoint) -> Self {
                    return Point::try_from(affine_point)
                        .map(MaybePoint::Valid)
                        .unwrap_or(MaybePoint::Infinity);
                }
            }

            impl From<Point> for p521::AffinePoint {
                fn from(point: Point) -> Self {
                    return p521::AffinePoint::from(p521::PublicKey::from(point));
                }
            }

            impl From<MaybePoint> for p521::AffinePoint {
                fn from(point: MaybePoint) -> Self {
                    match point {
                        MaybePoint::Infinity => p521::AffinePoint::IDENTITY,
                        MaybePoint::Valid(point) => p521::AffinePoint::from(point),
                    }
                }
            }
        }
    }
}

const POINT_INFINITY_COMPRESSED_STR: &str =
    match std::str::from_utf8(&[b'0'; 2 * COMPRESSED_POINT_BYTES]) {
        Ok(zeros) => zeros,
        Err(_) => unreachable!(),
    };
const POINT_INFINITY_UNCOMPRESSED_STR: &str =
    match std::str::from_utf8(&[b'0'; 2 * UNCOMPRESSED_POINT_BYTES]) {
        Ok(zeros) => zeros,
        Err(_) => unreachable!(),
    };

mod encodings {
    use super::*;

    impl std::fmt::LowerHex for Point {
        /// Formats the Point as a DER-compressed hex string in lower case.
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            if f.sign_plus() {
                let mut buffer = [0; 2 * UNCOMPRESSED_POINT_BYTES];
                let encoded =
                    base16ct::lower::encode_str(&self.serialize_uncompressed(), &mut buffer)
                        .unwrap();
                f.write_str(encoded)
            } else {
                let mut buffer = [0; 2 * COMPRESSED_POINT_BYTES];
                let encoded = base16ct::lower::encode_str(&self.serialize(), &mut buffer).unwrap();
                f.write_str(encoded)
            }
        }
    }
    impl std::fmt::UpperHex for Point {
        /// Formats the Point as a DER-compressed hex string in upper case.
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            if f.sign_plus() {
                let mut buffer = [0; 2 * UNCOMPRESSED_POINT_BYTES];
                let encoded =
                    base16ct::upper::encode_str(&self.serialize_uncompressed(), &mut buffer)
                        .unwrap();
                f.write_str(encoded)
            } else {
                let mut buffer = [0; 2 * COMPRESSED_POINT_BYTES];
                let encoded = base16ct::upper::encode_str(&self.serialize(), &mut buffer).unwrap();
                f.write_str(encoded)
            }
        }
    }

    impl std::fmt::LowerHex for MaybePoint {
        /// Formats the Point as a DER-compressed hex string in lower case.
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            match self {
                Valid(point) => point.fmt(f),
                Infinity => {
                    if f.sign_plus() {
                        f.write_str(POINT_INFINITY_UNCOMPRESSED_STR)
                    } else {
                        f.write_str(POINT_INFINITY_COMPRESSED_STR)
                    }
                }
            }
        }
    }

    impl std::fmt::UpperHex for MaybePoint {
        /// Formats the Point as a DER-compressed hex string in upper case.
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            match self {
                Valid(point) => point.fmt(f),
                Infinity => <Self as std::fmt::LowerHex>::fmt(self, f),
            }
        }
    }

    impl std::fmt::Display for Point {
        /// Serializes and displays the point as a compressed point
        /// in hex format.
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            <Self as std::fmt::LowerHex>::fmt(self, f)
        }
    }

    impl std::fmt::Display for MaybePoint {
        /// Serializes and displays the point as a compressed point
        /// in hex format.
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            <Self as std::fmt::LowerHex>::fmt(self, f)
        }
    }

    impl std::str::FromStr for Point {
        type Err = InvalidPointString;

        /// Parses a point from a compressed or uncompressed DER encoded hex string.
        /// The input string should be either [`COMPRESSED_POINT_BYTES`] or
        /// [`UNCOMPRESSED_POINT_BYTES`] bytes, hex-encoded.
        fn from_str(s: &str) -> Result<Self, Self::Err> {
            Self::from_hex(s)
        }
    }

    impl std::str::FromStr for MaybePoint {
        type Err = InvalidPointString;

        /// Parses a point from a compressed or uncompressed DER encoded hex string.
        /// The input string should be either [`COMPRESSED_POINT_BYTES`] or
        /// [`UNCOMPRESSED_POINT_BYTES`] bytes, hex-encoded.
        ///
        /// Returns [`MaybePoint::Infinity`] if the input is hex-encoded zero bytes
        /// of either width.
        fn from_str(s: &str) -> Result<Self, Self::Err> {
            Self::from_hex(s)
        }
    }

    impl TryFrom<&[u8]> for Point {
        type Error = InvalidPointBytes;

        /// Parses a compressed or uncompressed DER encoding of a point. See
        /// [`Point::serialize`] and [`Point::serialize_uncompressed`]. The slice
        /// length should be either [`COMPRESSED_POINT_BYTES`] or
        /// [`UNCOMPRESSED_POINT_BYTES`] for compressed and uncompressed encodings
        /// respectively.
        ///
        /// Returns [`InvalidPointBytes`] if the bytes do not represent a valid
        /// non-infinity curve point.
        fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
            // P-521 takes libp521's packed 66-byte form, and SEC1 as well.

            let decode_result = match crate::backend::unpack(bytes) {
                Some(sec) => p521::PublicKey::from_sec1_bytes(&sec),
                None => p521::PublicKey::from_sec1_bytes(bytes),
            };

            decode_result
                .map(Point::from)
                .map_err(|_| InvalidPointBytes)
        }
    }

    impl TryFrom<&[u8]> for MaybePoint {
        type Error = InvalidPointBytes;

        /// Parses a compressed or uncompressed DER encoding of a point. See
        /// [`MaybePoint::serialize`] and [`MaybePoint::serialize_uncompressed`].
        ///
        /// Returns [`InvalidPointBytes`] if the bytes do not represent a valid
        /// curve point, or if `bytes.len()` is neither [`COMPRESSED_POINT_BYTES`]
        /// nor [`UNCOMPRESSED_POINT_BYTES`].
        ///
        /// Also accepts zero bytes of either width, which is interpreted as the
        /// point at infinity.
        ///
        /// On P-521 the 66 zero bytes are the packed encoding of a finite
        /// point (x = 0), and libp521 gives infinity no encoding, so they
        /// decode to that point; only the uncompressed zeros mean infinity.
        fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
            let infinity = bytes.ct_eq(&[0; UNCOMPRESSED_POINT_BYTES]);
            if bool::from(infinity) {
                return Ok(MaybePoint::Infinity);
            }
            Point::try_from(bytes).map(Valid)
        }
    }

    impl TryFrom<&[u8; COMPRESSED_POINT_BYTES]> for Point {
        type Error = InvalidPointBytes;

        /// Parses a compressed DER encoding of a point. See [`Point::serialize`].
        /// Returns [`InvalidPointBytes`] if the bytes do not represent a valid
        /// non-infinity curve point.
        fn try_from(bytes: &[u8; COMPRESSED_POINT_BYTES]) -> Result<Self, Self::Error> {
            Self::try_from(bytes as &[u8])
        }
    }

    impl TryFrom<&[u8; COMPRESSED_POINT_BYTES]> for MaybePoint {
        type Error = InvalidPointBytes;

        /// Parses a compressed DER encoding of a point. See [`MaybePoint::serialize`].
        /// Returns [`InvalidPointBytes`] if the bytes do not represent a valid
        /// curve point.
        ///
        /// Also accepts [`COMPRESSED_POINT_BYTES`] zero bytes, which is interpreted as the point at infinity.
        fn try_from(bytes: &[u8; COMPRESSED_POINT_BYTES]) -> Result<Self, Self::Error> {
            // On P-521 the packed zeros are a finite point; see `TryFrom<&[u8]>`.

            Point::try_from(bytes).map(Valid)
        }
    }

    impl TryFrom<[u8; COMPRESSED_POINT_BYTES]> for Point {
        type Error = InvalidPointBytes;

        /// Parses a compressed DER encoding of a point. See [`Point::serialize`].
        /// Returns [`InvalidPointBytes`] if the bytes do not represent a valid
        /// non-infinity curve point.
        fn try_from(bytes: [u8; COMPRESSED_POINT_BYTES]) -> Result<Self, Self::Error> {
            Self::try_from(&bytes)
        }
    }

    impl TryFrom<[u8; COMPRESSED_POINT_BYTES]> for MaybePoint {
        type Error = InvalidPointBytes;

        /// Parses a compressed DER encoding of a point. See [`MaybePoint::serialize`].
        /// Returns [`InvalidPointBytes`] if the bytes do not represent a valid
        /// curve point.
        ///
        /// Also accepts [`COMPRESSED_POINT_BYTES`] zero bytes, which is interpreted as the point at infinity.
        fn try_from(bytes: [u8; COMPRESSED_POINT_BYTES]) -> Result<Self, Self::Error> {
            Self::try_from(&bytes)
        }
    }

    impl TryFrom<&[u8; UNCOMPRESSED_POINT_BYTES]> for Point {
        type Error = InvalidPointBytes;

        /// Parses an uncompressed DER encoding of a point. See [`Point::serialize_uncompressed`].
        /// Returns [`InvalidPointBytes`] if the bytes do not represent a valid
        /// non-infinity curve point.
        fn try_from(bytes: &[u8; UNCOMPRESSED_POINT_BYTES]) -> Result<Self, Self::Error> {
            Self::try_from(bytes as &[u8])
        }
    }

    impl TryFrom<&[u8; UNCOMPRESSED_POINT_BYTES]> for MaybePoint {
        type Error = InvalidPointBytes;

        /// Parses an uncompressed DER encoding of a point. See [`MaybePoint::serialize_uncompressed`].
        /// Returns [`InvalidPointBytes`] if the bytes do not represent a valid
        /// curve point.
        ///
        /// Also accepts [`UNCOMPRESSED_POINT_BYTES`] zero bytes, which is interpreted as the point at infinity.
        fn try_from(bytes: &[u8; UNCOMPRESSED_POINT_BYTES]) -> Result<Self, Self::Error> {
            if bool::from(bytes.ct_eq(&[0; UNCOMPRESSED_POINT_BYTES])) {
                return Ok(MaybePoint::Infinity);
            }
            Point::try_from(bytes).map(Valid)
        }
    }

    impl TryFrom<[u8; UNCOMPRESSED_POINT_BYTES]> for Point {
        type Error = InvalidPointBytes;
        /// Parses an uncompressed DER encoding of a point. See [`Point::serialize_uncompressed`].
        /// Returns [`InvalidPointBytes`] if the bytes do not represent a valid
        /// non-infinity curve point.
        fn try_from(bytes: [u8; UNCOMPRESSED_POINT_BYTES]) -> Result<Self, Self::Error> {
            Self::try_from(&bytes)
        }
    }

    impl TryFrom<[u8; UNCOMPRESSED_POINT_BYTES]> for MaybePoint {
        type Error = InvalidPointBytes;
        /// Parses an uncompressed DER encoding of a point. See [`MaybePoint::serialize_uncompressed`].
        /// Returns [`InvalidPointBytes`] if the bytes do not represent a valid
        /// curve point.
        ///
        /// Also accepts [`UNCOMPRESSED_POINT_BYTES`] zero bytes, which is interpreted as the point at infinity.
        fn try_from(bytes: [u8; UNCOMPRESSED_POINT_BYTES]) -> Result<Self, Self::Error> {
            Self::try_from(&bytes)
        }
    }

    impl From<Point> for [u8; UNCOMPRESSED_POINT_BYTES] {
        /// Serializes the point to DER-uncompressed format.
        fn from(point: Point) -> Self {
            point.serialize_uncompressed()
        }
    }

    impl From<MaybePoint> for [u8; UNCOMPRESSED_POINT_BYTES] {
        /// Serializes the point to DER-uncompressed format.
        ///
        /// Returns [`UNCOMPRESSED_POINT_BYTES`] zero bytes if `maybe_point == MaybePoint::Infinity`.
        fn from(maybe_point: MaybePoint) -> Self {
            maybe_point.serialize_uncompressed()
        }
    }

    impl From<Point> for [u8; COMPRESSED_POINT_BYTES] {
        /// Serializes the point to DER-compressed format.
        fn from(point: Point) -> Self {
            point.serialize()
        }
    }

    impl From<MaybePoint> for [u8; COMPRESSED_POINT_BYTES] {
        /// Serializes the point to DER-compressed format.
        ///
        /// Returns [`COMPRESSED_POINT_BYTES`] zero bytes if `maybe_point == MaybePoint::Infinity`.
        fn from(maybe_point: MaybePoint) -> Self {
            maybe_point.serialize()
        }
    }
}

impl ConditionallySelectable for Point {
    /// Conditionally selects one of two points in constant time. No timing
    /// information about the value of either point will be leaked.
    #[inline]
    fn conditional_select(&a: &Self, &b: &Self, choice: subtle::Choice) -> Self {
        return {
            let mut nonidentity = a.inner.to_nonidentity();
            nonidentity.conditional_assign(&b.inner.to_nonidentity(), choice);
            let inner = p521::PublicKey::from(nonidentity);
            Point { inner }
        };
    }
}

impl ConditionallySelectable for MaybePoint {
    /// Conditionally selects one of two points in constant time. This may operate
    /// in non-constant time if one of the two points is infinity, but no timing
    /// information about the content of a non-infinity point will be leaked
    #[inline]
    fn conditional_select(&a: &Self, &b: &Self, choice: subtle::Choice) -> Self {
        return {
            let mut affine = match a {
                MaybePoint::Infinity => p521::AffinePoint::IDENTITY,
                MaybePoint::Valid(point) => point.inner.as_affine().clone(),
            };
            let b_affine = match b {
                MaybePoint::Infinity => p521::AffinePoint::IDENTITY,
                MaybePoint::Valid(point) => point.inner.as_affine().clone(),
            };
            affine.conditional_assign(&b_affine, choice);

            let maybe_point_opt = Option::<p521::elliptic_curve::point::NonIdentity<_>>::from(
                p521::elliptic_curve::point::NonIdentity::new(affine),
            );

            maybe_point_opt
                .map(p521::PublicKey::from)
                .map(MaybePoint::from)
                .unwrap_or(MaybePoint::Infinity)
        };
    }
}

/// The type `P` can be either [`Point`] or [`MaybePoint`], or any type
/// that converts to [`MaybePoint`]. This allows iterators of this type
/// `P` to be summed to an elliptic curve point efficiently.
impl<P> std::iter::Sum<P> for MaybePoint
where
    MaybePoint: From<P>,
{
    fn sum<I>(mut iter: I) -> Self
    where
        I: Iterator<Item = P>,
    {
        let mut sum = MaybePoint::Infinity;
        let mut chunk = [MaybePoint::Infinity; 2048];
        let mut next: usize;

        loop {
            next = 0;
            while next < chunk.len() {
                if let Some(point) = iter.next() {
                    chunk[next] = MaybePoint::from(point);
                    next += 1;
                } else {
                    break;
                }
            }

            sum += MaybePoint::sum(&chunk[..next]);
            if next < chunk.len() {
                return sum;
            }
        }
    }
}

#[cfg(feature = "num-traits")]
impl num_traits::Zero for MaybePoint {
    fn zero() -> Self {
        Infinity
    }
    fn is_zero(&self) -> bool {
        self == &Infinity
    }
}
