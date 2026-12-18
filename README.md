# XMuSig2

MuSig2 Schnorr multisignatures on secp256k1, P-384 and P-521. A fork
of [musig2](https://github.com/conduition/musig2) 0.1.1 and
[secp](https://github.com/conduition/secp) 0.3.0 with the curve chosen at build
time.

- **secp256k1** is byte-identical to BIP-327.
- **P-521** runs libp521 draft 4, the scheme proposed for Waystone's P-521
  key type: packed 66-byte points with no x-only keys, SHAKE256 hashes, and
  its own key aggregation and nonce generation. It reproduces libp521's
  vectors byte for byte ([`docs/LIBP521.md`](docs/LIBP521.md)).
- **P-384** runs the BIP-327-shaped suite `PQMuSig2-P384-SHA384-v0`.
  SHA-256's 32 bytes cannot reach every scalar of a 384-bit order, so it uses
  RFC 9380 hashes; an independent Python implementation generates its test
  vectors ([`docs/CIPHERSUITES.md`](docs/CIPHERSUITES.md)).

None of these curves resists a quantum computer. The repo measures what moving
BitVM2's MuSig2 off secp256k1 onto a wider curve costs.

> **Research code.** Read [`ADVERSARIAL.md`](ADVERSARIAL.md) first: 18 defects
> recorded, 15 fixed. Three are open: the P-384 and P-521 reduction has no
> constant-time audit, those paths have never been tested against an
> adversary, and an adaptor point is not bound into the nonce coefficient. The
> P-384 and P-521 paths are measurement devices.

## Performance

| | secp256k1 | P-384 | P-521 |
|---|---:|---:|---:|
| Public key | 32 B (x-only) | 48 B (x-only) | 66 B (packed) |
| Signature | 64 B | 96 B | 132 B |
| Public nonce, per signer | 66 B | 98 B | 132 B |
| Partial signature, per signer | 32 B | 48 B | 66 B |

| Median time | secp256k1 (libsecp256k1) | secp256k1 (k256) | P-384 | P-521 |
|---|---:|---:|---:|---:|
| Sign, one signer | 45 µs | 57 µs | 322 µs | 311 µs |
| Verify | 105 µs | 156 µs | 1.38 ms | 1.19 ms |
| Key aggregation, 4 keys | 170 µs | 299 µs | 3.25 ms | 2.38 ms |
| 2-of-2 session, end to end | 0.92 ms | 1.52 ms | 12.6 ms | 12.0 ms |

P-384 and P-521 run 5–11× slower than k256, the like-for-like baseline: all
three are RustCrypto curves. Against libsecp256k1 they are 7–19× slower. The
session row covers both signers' nonces and partial signatures, aggregation,
and verifying the result (`aggregate_and_verify` in
`musig2/benches/protocol.rs`). Signers hold a `Keypair`, so the public key is
derived once, not per signature. On the RustCrypto curves, `dG` reads a
precomputed generator table, and verification uses variable-time arithmetic
on its public inputs (`secp::vartime`).

A 100-signer session, the committee size of a BitVM-style pre-signing
workload (`musig2/benches/committee.rs`):

| Median time, 100 signers | secp256k1 (libsecp256k1) | secp256k1 (k256) | P-384 | P-521 |
|---|---:|---:|---:|---:|
| Key aggregation | 5.0 ms | 8.8 ms | 110 ms | 82 ms |
| Verify all 100 partial signatures | 19.2 ms | 30.3 ms | 283 ms | 214 ms |
| Aggregate and verify the final signature | 0.27 ms | 0.44 ms | 4.1 ms | 3.6 ms |

Before the generator tables and variable-time verification, the P-521
column read 125 ms, 522 ms and 9.5 ms.

### P-521 verification paths, libp521 Draft 4 and Draft 5

`musig2/benches/matrix.rs` times every way to check partial signatures,
under Draft 4 (`p521`) and Draft 5 (`p521-short-challenge`, the 256-bit
challenge). Session contexts are built inside the timed operation. Full
tables for 10, 32, 100 and 256 signers, peak heap and method:
[docs/BENCHMARK-MATRIX.md](docs/BENCHMARK-MATRIX.md).

| Median time, P-521 | 100 signers, v4 | 100 signers, v5 | 256 signers, v4 | 256 signers, v5 |
|---|---:|---:|---:|---:|
| Verify the aggregated signature (`verify_single`) | 1.40 ms | 0.90 ms | 1.42 ms | 0.91 ms |
| `verify_partial` for each share | 273 ms | 262 ms | 692 ms | 669 ms |
| One `SessionVerificationContext`, `verify` for each share | 161 ms | 153 ms | 408 ms | 386 ms |
| One batch (`verify_batch`) | 36 ms | 36 ms | 85 ms | 85 ms |
| Find one bad share (`verify_batch`, bisection) | 107 ms | 108 ms | 244 ms | 245 ms |
| 10 sessions, `verify_batch` each | 344 ms | 360 ms | 807 ms | 828 ms |
| 10 sessions, one `verify_batch_across_sessions` | 234 ms | 245 ms | 514 ms | 522 ms |

- **Draft 5 speeds up single Schnorr verification only**, by 36%. The
  partial-signature paths are unchanged within this machine's noise (about
  ±5%).
- **The verifier-side techniques do the rest under either draft.**
  - `SessionVerificationContext` computes the session's `b`, final nonce and
    challenge once.
  - `verify_batch` checks all shares as one random linear combination with
    256-bit weights, with the session's `b` and `e` factored out of it.
  - `verify_batch_across_sessions` merges each signer's key terms across
    sessions.
- **Failures are traced.** When a batch fails, bisection finds the bad shares,
  and each reported share is confirmed on its own.
- **Memory is bounded.** Batches are checked in chunks of at most
  `MAX_BATCH_TERMS` terms. With 100 signers per session, the batch-memory
  bench peaks under 22 MiB however many sessions are batched.

Criterion, one pinned core of a shared Xeon Platinum 8375C, rustc 1.100,
2026-12-18, RustCrypto curves on the 0.14 line. All columns of each table are from one run;
this machine was noisier than on 2026-12-09, when libsecp256k1 signed in 37 µs.

## Run

```bash
cd musig2
cargo test --features rand                                    # secp256k1
for f in k256 p384 p521; do cargo test --no-default-features --features $f,rand --lib --tests; done
python3 -I reference/suites.py --check                        # regenerate the suite vectors
cargo bench --features rand                                   # secp256k1 (libsecp256k1)
cargo bench --no-default-features --features p521,rand --bench committee   # 100 signers
cargo bench --no-default-features --features p521,rand --bench cross_session   # 100 signers, 10 sessions
cargo bench --no-default-features --features p521,rand        # or k256, p384
```

## Docs

| | |
|---|---|
| [`ADVERSARIAL.md`](ADVERSARIAL.md) | Every defect, fixed and open |
| [`docs/CIPHERSUITES.md`](docs/CIPHERSUITES.md) | The P-384 and P-521 suites and their test vectors |
| [`docs/LIBP521.md`](docs/LIBP521.md) | P-521's libp521 draft 4 scheme: differences from BIP-327, conformance, departures |
| [`docs/FOUR-CURVES.md`](docs/FOUR-CURVES.md) | Test results, including sessions of 3 to 21 parties |
| [`docs/WIDTH-ANALYSIS.md`](docs/WIDTH-ANALYSIS.md) | Why a wider curve is a different scheme |
| [`docs/PROVENANCE.md`](docs/PROVENANCE.md) | What changed from upstream |
| [`docs/PUBLISHING.md`](docs/PUBLISHING.md) | Why this carries no version number |

`musig2/` is the protocol, `secp/` the four curve backends, `analysis/` the
original width analysis.

## License

Unlicense, matching both upstream crates. See [`NOTICE`](NOTICE) for
attribution.
