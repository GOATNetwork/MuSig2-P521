# Arithmetic and encoding

```rust
use secp::{G, MaybePoint, MaybeScalar, Point, Scalar, SCALAR_BYTES};

let secret = Scalar::two();
let public = secret * G;
assert_eq!(public, secret.base_point_mul());
assert_eq!(Point::from_slice(&public.serialize()).unwrap(), public);
assert_eq!(Scalar::from_slice(&secret.serialize()).unwrap(), secret);
assert_eq!(secret.serialize().len(), SCALAR_BYTES);
assert_eq!(secret * secret.invert(), Scalar::one());
assert_eq!(public + (-public), MaybePoint::Infinity);
assert_eq!(secret + (-secret), MaybeScalar::Zero);
```

`Scalar` and `Point` exclude zero and infinity respectively. Operations that
can produce those values return `MaybeScalar` or `MaybePoint`; use
`not_zero()` or `not_inf()` to recover the nonzero types.

The `rand` feature adds `Scalar::random`. The `serde` feature adds
serialization. Conversions to and from RustCrypto `p521` types are available
without a feature flag.
