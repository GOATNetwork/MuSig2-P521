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

Times of single operations on one core of a Xeon Platinum 8375C (Ice Lake), best of four runs on a shared host
(load about 10), next to the portable build of the P-521 code of crypto-notes note 000002 (fastp, plain C and Rust
with no assembly; ECDSA, whose signing and verification take the same point operations as Schnorr's) in the same
runs:

| µs | Draft 4 | Draft 5 | fastp, portable |
|---|---:|---:|---:|
| `Keypair::new` (constant-time `k·G`) | 114 | 115 | 52 |
| `sign_solo` | 121 | 118 | 56 |
| `verify_single` | 460 | 268 | 278 |
| `PreparedPubkey::new` | 1,128 | 1,083 | 1,320 |
| `verify_single_prepared` | 189 | 152 | 56 |

Draft 5 verifies faster because its challenge is 256 bits wide. fastp's assembly, with AVX-512 IFMA on this core, is
another 4–9× faster than its portable build; this crate has no assembly, and its field arithmetic is RustCrypto's.

Other P-521 session and batch verification results
for Drafts 4 and 5 are in the [benchmark matrix](docs/BENCHMARK-MATRIX.md),
and the measurements of the multi-curve revision, including its secp256k1
comparison, are kept as [performance history](docs/PERFORMANCE.md); they
have not been remeasured for the P-521-only code.
Schnorr signing, verification and share verification on P-256 and P-521,
measured with the same RustCrypto code, are compared in
[P-256 against P-521](docs/P256-VS-P521.md).
The benchmarks are in [`musig2/benches/`](musig2/benches/) and
[`curve-bench/`](curve-bench/).

## Constant-time `k·G`

`Scalar::base_point_mul`, and with it `Scalar * G`, key generation, nonces and signing, uses a signed comb in
[`secp/src/comb.rs`](secp/src/comb.rs), after note 000002 of Anthropic's
[crypto-notes](https://github.com/anthropics/crypto-notes), chapters 5 and 6; no code is copied. Of `k` and `n − k`,
the one below `2^520` is taken, its lowest bit set, and `G` subtracted at the end if that bit was clear. Its 520
signed bit positions are read by eight tables of five teeth over thirteen columns (128 affine points, 18 KB): 104
mixed additions and 12 doublings, with each table scanned whole for its entry. All the weights add up to less than
`n`, so by the note's odd-digit lemma no addition or doubling meets an exceptional case for any scalar, and the
incomplete Jacobian formulas need no branch and no masked correction. In one run on a loaded Xeon Platinum 8375C it
took 204 µs where RustCrypto's `k·G` took 330 µs (1.6×).

## Sums of public points

The variable-time paths, which take public inputs only, use methods from Anthropic's
[crypto-notes](https://github.com/anthropics/crypto-notes), note 000002, chapter 3, ported to RustCrypto's field
arithmetic in [`secp/src/vartime/trees.rs`](secp/src/vartime/trees.rs); no code is copied.

- `MaybePoint::sum_vartime` adds affine points level by level over one common denominator, with the symmetric form
  of the chord formula (five multiplications a sum), and inverts once at the end. Key and nonce aggregation use it.
- `MaybePoint::lincomb_vartime` and `lincomb_vartime_slice` below the Pippenger threshold share one chain of
  doublings across all terms. Every step is a mixed addition of an affine table entry, and the tables of all terms
  share one inversion. Every verification path uses them.
- `lincomb_vartime_slice` from 160 terms uses Pippenger's bucket method. The buckets of every window are summed
  together as one forest over a common denominator, with one inversion a window, and folded with mixed additions.
  Batch verification uses it: in one run, 200 shares of one session took 30 ms instead of 52 ms, and ten sessions of
  100 signers 99 ms instead of 214 ms.
- `MaybePoint::lincomb_with_generator_vartime` puts `s·G` on the same chain of doublings, with the digits of `s`
  read from eight tables of 64 odd multiples, of `G`, `2^72·G`, ..., `2^504·G`, built once. The generator adds about
  one mixed addition per nine bits and never lengthens the chain beyond 72 doublings. Single, adaptor and partial-signature
  verification use it: their arithmetic took 1.22–1.29× less time under Draft 4 and 1.24–1.49× under Draft 5.
- `secp::vartime::PointTable` holds the same eight tables for any public point (74 KB), and
  `MaybePoint::lincomb_with_tables_vartime` reads its digits from them, cut into 72-bit parts as the generator's are.
  `musig2::PreparedPubkey` keeps them for a key that verifies many signatures, such as a committee's aggregated
  key, and `verify_single_prepared` and `adaptor::verify_single_prepared` use them. Under Draft 4, whose challenge is
  full width, the chain shrinks from 521 doublings to 72; in one run on a loaded host verification took 2.4× less
  time (1.8× under Draft 5). Building the tables takes about as long as two verifications.
- `MaybePoint::multiply_each_vartime` computes `k·P` for many pairs whose tables, and whose results, share one
  inversion. Key aggregation uses it for the effective keys.
- An exceptional case, two points with one x-coordinate or a result at infinity, falls back to RustCrypto's complete
  formulas.

When the sums and linear combinations above were introduced, medians on one core of a Xeon Platinum 8375C under
heavy load, the code before and after them run alternately:

| | before | after | |
|---|---:|---:|---:|
| `verify_single` | 1.35 ms | 0.99 ms | 1.4× |
| `verify_partial`, 2 signers | 2.62 ms | 1.73 ms | 1.5× |
| `verify_batch`, 100 shares | 35.3 ms | 31.4 ms | 1.1× |
| `KeyAggContext::new`, 2 keys | 1.13 ms | 0.73 ms | 1.5× |
| `KeyAggContext::new`, 10 keys | 9.3 ms | 5.6 ms | 1.7× |
| `KeyAggContext::new`, 100 keys | 119 ms | 70 ms | 1.7× |
| `AggNonce::sum`, 10 nonces | 103 µs | 72 µs | 1.4× |
| 2-of-2 session with key aggregation | 21.4 ms | 16.9 ms | 1.3× |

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
