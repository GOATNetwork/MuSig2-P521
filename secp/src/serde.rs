#![cfg(feature = "serde")]
use super::{
    MaybePoint, MaybeScalar, Point, Scalar, COMPRESSED_POINT_BYTES, SCALAR_BYTES,
    UNCOMPRESSED_POINT_BYTES,
};

use serde::{Deserialize, Deserializer, Serialize, Serializer};

impl Serialize for Scalar {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serdect::array::serialize_hex_lower_or_bin(&self.serialize(), serializer)
    }
}

impl<'de> Deserialize<'de> for Scalar {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let maybe_scalar = MaybeScalar::deserialize(deserializer)?;
        maybe_scalar.not_zero().map_err(|_| {
            serde::de::Error::invalid_value(
                serde::de::Unexpected::Other("zero scalar"),
                &"a non-zero scalar",
            )
        })
    }
}

impl Serialize for MaybeScalar {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serdect::array::serialize_hex_lower_or_bin(&self.serialize(), serializer)
    }
}

impl<'de> Deserialize<'de> for MaybeScalar {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let mut bytes = [0; SCALAR_BYTES];
        serdect::array::deserialize_hex_or_bin(&mut bytes, deserializer)?;
        MaybeScalar::try_from(bytes).map_err(|_| {
            serde::de::Error::invalid_value(
                serde::de::Unexpected::Bytes(&bytes),
                &format!("a {SCALAR_BYTES}-byte array representing a scalar").as_str(),
            )
        })
    }
}

impl Serialize for Point {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serdect::array::serialize_hex_lower_or_bin(&self.serialize(), serializer)
    }
}

impl<'de> Deserialize<'de> for Point {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let maybe_point = MaybePoint::deserialize(deserializer)?;
        maybe_point.not_inf().map_err(|_| {
            serde::de::Error::invalid_value(
                serde::de::Unexpected::Other("infinity curve point"),
                &"a non-infinity curve point",
            )
        })
    }
}

impl Serialize for MaybePoint {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        // On P-521, 66 zero bytes are the packed point with x = 0, so infinity
        // uses the uncompressed zeros, the only encoding that decodes to it.

        if *self == MaybePoint::Infinity {
            return serdect::array::serialize_hex_lower_or_bin(
                &[0u8; UNCOMPRESSED_POINT_BYTES],
                serializer,
            );
        }
        serdect::array::serialize_hex_lower_or_bin(&self.serialize(), serializer)
    }
}

impl<'de> Deserialize<'de> for MaybePoint {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let mut buffer = [0; UNCOMPRESSED_POINT_BYTES];
        let bytes = serdect::slice::deserialize_hex_or_bin(&mut buffer, deserializer)?;
        MaybePoint::try_from(bytes).map_err(|_| {
            serde::de::Error::invalid_value(
                serde::de::Unexpected::Bytes(&bytes),
                &format!(
                    "a {COMPRESSED_POINT_BYTES}- or {UNCOMPRESSED_POINT_BYTES}-byte array \
                     representing a curve point or infinity"
                )
                .as_str(),
            )
        })
    }
}
