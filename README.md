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
simulator's state correspondence and step count, the inequality of
Theorem 1 with the same loss, and Corollary 1, for an abstract prime-order
group and typed adversaries. It also constructs a concrete 521-bit group
that meets every group hypothesis, and proves that the group order of
secp521r1 is prime. The Lean README lists what stays outside the checked
statement, including the point arithmetic of secp521r1 and the byte encoding.

The paper quotes the published [verification measurements](docs/BENCHMARK-MATRIX.md).
The theorem excludes concrete nonce derivation, arbitrary byte-level
adversaries, tweaks, adaptor signatures and randomized batch acceptance.

## Sizes and performance

| Wire size | secp256k1 MuSig2 | P-521 |
|---|---:|---:|
| Public key | 32 B (x-only) | 66 B (packed) |
| Signature | 64 B | 132 B |
| Public nonce, per signer | 66 B | 132 B |
| Partial signature, per signer | 32 B | 66 B |

Timings are not quoted here. P-521 session and batch verification results
for Drafts 4 and 5 are in the [benchmark matrix](docs/BENCHMARK-MATRIX.md),
and the measurements of the multi-curve revision, including its secp256k1
comparison, are kept as [performance history](docs/PERFORMANCE.md); they
have not been remeasured for the P-521-only code.
Schnorr signing, verification and share verification on P-256 and P-521,
measured with the same RustCrypto code, are compared in
[P-256 against P-521](docs/P256-VS-P521.md).
The benchmarks are in [`musig2/benches/`](musig2/benches/) and
[`curve-bench/`](curve-bench/).

## Sums of public points

Key aggregation and nonce aggregation use methods from Anthropic's
[crypto-notes](https://github.com/anthropics/crypto-notes), note 000002, chapter 3, ported to RustCrypto's field
arithmetic in [`secp/src/vartime/trees.rs`](secp/src/vartime/trees.rs); no code is copied.

- `MaybePoint::sum_vartime` adds affine points level by level over one common denominator, with the symmetric form
  of the chord formula (five multiplications a sum), and inverts once at the end.
- `MaybePoint::multiply_each_vartime` computes `k·P` for many pairs with signed 5-bit digits. Every step is a mixed
  addition of an affine table entry; the tables of all points share one inversion, and so do the results.
- An exceptional case, two points with one x-coordinate, falls back to RustCrypto's complete formulas.

Both are variable time and take public inputs only. Medians on one core of a Xeon Platinum 8375C under load, the
previous code and this one run alternately:

| | before | after | |
|---|---:|---:|---:|
| `KeyAggContext::new`, 2 keys | 1.13 ms | 0.73 ms | 1.5× |
| `KeyAggContext::new`, 10 keys | 10.1 ms | 5.9 ms | 1.7× |
| `KeyAggContext::new`, 100 keys | 119 ms | 70 ms | 1.7× |
| `AggNonce::sum`, 10 nonces | 103 µs | 72 µs | 1.4× |
| 2-of-2 session with key aggregation | 25.8 ms | 20.0 ms | 1.3× |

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
limitations are recorded in [ADVERSARIAL.md](ADVERSARIAL.md).

## License

Unlicense, matching both upstream crates. See [NOTICE](NOTICE) and
[provenance](docs/PROVENANCE.md) for attribution.
