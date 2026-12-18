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
| Same, through one `SessionVerificationContext` | | | | 108 ms |
| Same, as one batch (`verify_batch`) | | | | 44 ms |
| Find one bad share among 100 (`verify_batch`, bisection) | | | | 95 ms |
| Aggregate and verify the final signature | 0.27 ms | 0.44 ms | 4.1 ms | 3.6 ms |

Before the generator tables and variable-time verification, the P-521
column read 125 ms, 522 ms and 9.5 ms. `SessionVerificationContext` computes
the session's nonce coefficient, final nonce and challenge once instead of per
signer; in a separate run on the same machine it took 108 ms where
`verify_partial` for each signer took 202 ms. `verify_batch` checks all 100 as one random
linear combination with 256-bit weights; in a later, noisier run it took
44 ms where the shared context took 137 ms. When a batch fails, `verify_batch` finds the bad
shares by bisection; for one bad share among 100 that took 95 ms where a
failed batch followed by checking every share took 151 ms.

Many sessions by the same committee (`musig2/benches/cross_session.rs`),
P-521, 100 signers per session:

| Median time | 1 session | 10 sessions |
|---|---:|---:|
| `verify_batch` once per session | 51 ms | 473 ms |
| `verify_batch_across_sessions` | 51 ms | 246 ms |

Across sessions, each signer's effective-key terms merge into one, so ten
sessions combine about 2,100 points instead of 3,000. From 512 points,
`secp::vartime` switches from interleaved wNAF to Pippenger's bucket method
with signed digits; before that switch the ten-session row read 312 ms. The
10-session rows are from a later run than the 1-session rows' first
measurement, on the same machine.

Criterion, one pinned core of a shared Xeon Platinum 8375C, rustc 1.100,
2026-12-18, RustCrypto curves on the 0.14 line. All columns are from one run;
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
