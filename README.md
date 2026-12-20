# MuSig2-P521

MuSig2 Schnorr multisignatures over P-521, forked from
[conduition/musig2](https://github.com/conduition/musig2) 0.1.1 and
[conduition/secp](https://github.com/conduition/secp) 0.3.0.

P-521 is the only backend. The protocol follows libp521 Draft 4: SHAKE256,
66-byte packed public keys, and 132-byte signatures. The optional
`p521-short-challenge` feature selects Draft 5; the two drafts are not
interoperable. See [libp521 compatibility](docs/LIBP521.md).

The layout follows upstream MuSig2:

- `musig2/`: key aggregation, nonces, two signing rounds, partial signing,
  signature aggregation, and verification.
- `secp/`: `Scalar`, `Point`, their zero/infinity variants, and P-521 arithmetic
  backed by RustCrypto's `p521` crate.

The functional API and `FirstRound` / `SecondRound` API are retained, along
with adaptor signatures, session verification, and batch verification.
See the [API guide](musig2/doc/API.md).

## Paper

**A 256-Bit Challenge for Two-Round Schnorr Multisignatures on P-521**

Stephen Duan, GOAT Network

[PDF](docs/paper/MuSig2-P521.pdf) ·
[LaTeX source](docs/paper/MuSig2-P521.tex) ·
[Lean proofs and reproduction instructions](formal/lean/README.md)

The paper studies ordinary untweaked signatures with adaptive signer lists,
ideal nonces and a 256-bit challenge. It gives an AOMDL reduction in the
algebraic group and random oracle models. The Lean development checks the
typed simulator's state correspondence, the resource bound and the
conditional work transfer. The probability reduction remains a mathematical
argument.

The paper quotes the published [verification measurements](docs/BENCHMARK-MATRIX.md).
The theorem excludes concrete nonce derivation, arbitrary byte-level
adversaries, tweaks, adaptor signatures and randomized batch acceptance.

## Performance compared with secp256k1 MuSig2

These are the recorded measurements from 2026-12-18, preserved from the
[multi-curve revision](https://github.com/GOATNetwork/MuSig2-P521/blob/07afb18/README.md#performance).
The secp256k1 columns measure this fork's MuSig2 implementation with
libsecp256k1 and RustCrypto k256, including the optimizations described in
[the performance history](docs/PERFORMANCE.md). They are not measurements
of an unmodified upstream release. P-521 uses libp521 Draft 4.

| Wire size | secp256k1 MuSig2 | P-521 |
|---|---:|---:|
| Public key | 32 B (x-only) | 66 B (packed) |
| Signature | 64 B | 132 B |
| Public nonce, per signer | 66 B | 132 B |
| Partial signature, per signer | 32 B | 66 B |

| Median time | secp256k1 (libsecp256k1) | secp256k1 (k256) | P-521 |
|---|---:|---:|---:|
| Sign, one signer | 45 µs | 57 µs | 311 µs |
| Verify | 105 µs | 156 µs | 1.19 ms |
| Key aggregation, 4 keys | 170 µs | 299 µs | 2.38 ms |
| 2-of-2 session, end to end | 0.92 ms | 1.52 ms | 12.0 ms |

| Median time, 100 signers | secp256k1 (libsecp256k1) | secp256k1 (k256) | P-521 |
|---|---:|---:|---:|
| Key aggregation | 5.0 ms | 8.8 ms | 82 ms |
| Verify all 100 partial signatures | 19.2 ms | 30.3 ms | 214 ms |
| Aggregate and verify the final signature | 0.27 ms | 0.44 ms | 3.6 ms |

Criterion medians, one pinned core of a shared Xeon Platinum 8375C,
rustc 1.100, RustCrypto curves on the 0.14 line. Each table's columns
come from the same run. Signing uses a `Keypair`, so the public key is
derived before timing. The 2-of-2 session includes both signers' nonces,
partial signatures, aggregation, and final verification. Shared-machine
load introduces run-to-run variation.

These results predate the P-521-only cleanup; they have not been remeasured
for this revision. The current benchmarks remain in
[`musig2/benches/`](musig2/benches/); reproducing the secp256k1 comparison
requires the historical multi-curve revision. Detailed P-521 session and
batch verification results for Drafts 4 and 5 are retained in the
[benchmark matrix](docs/BENCHMARK-MATRIX.md).

## Build and test

```sh
cargo test --workspace
cargo test --workspace --features rand,serde
cargo test --workspace --all-features
cargo check --workspace --all-targets --all-features
cargo bench -p musig2 --features rand --bench protocol
```

No curve feature is needed, including with `--no-default-features`.
`p521` remains an empty compatibility feature for existing build commands.
`rand` enables RNG-based convenience APIs and `serde` enables serialization.
The `secp` crate additionally offers `num-traits` and `cli-rng`.

This is research code, not an audited production implementation. Existing
limitations are recorded in [ADVERSARIAL.md](ADVERSARIAL.md). Historical
multi-curve measurements in `docs/` describe earlier revisions.

## License

Unlicense, matching both upstream crates. See [NOTICE](NOTICE) and
[provenance](docs/PROVENANCE.md) for attribution.
