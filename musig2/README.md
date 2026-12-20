# MuSig2-P521

A P-521 adaptation of conduition's MuSig2 crate. It retains the upstream
key aggregation, nonce, signing-round, and signature APIs. P-521 arithmetic
comes from the local `secp` crate and RustCrypto's `p521` implementation.

The default protocol is libp521 Draft 4, with packed 66-byte points,
132-byte signatures, and SHAKE256 protocol hashes. Enable
`p521-short-challenge` to select Draft 5. Both participants and verifiers
must use the same draft.

P-521 is always enabled. Optional features are `rand`, `serde`, and
`p521-short-challenge`; `p521` is a compatibility alias with no effect.

This fork is research code. See the repository's `ADVERSARIAL.md` for
existing limitations and `NOTICE` for upstream attribution.
