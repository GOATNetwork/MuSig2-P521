# secp: P-521 arithmetic

The arithmetic layer of MuSig2-P521, adapted from conduition/secp 0.3.0.
It retains the upstream `Scalar`, `MaybeScalar`, `Point`, `MaybePoint`, and
`G` APIs, with RustCrypto's `p521` as its only backend.

Scalars use 66 bytes. Packed points use libp521's 66-byte encoding;
uncompressed SEC1 points use 133 bytes. Public-input variable-time
operations are available in `vartime`.

P-521 is always enabled. Optional features are `rand`, `serde`, `num-traits`,
and `cli-rng`. The empty `p521` feature preserves existing build commands.
