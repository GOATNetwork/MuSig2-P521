# PQMuSig2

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
| Sign, one signer | 37 µs | 76 µs | 847 µs | 829 µs |
| Verify | 84 µs | 150 µs | 1.70 ms | 1.61 ms |
| Key aggregation, 4 keys | 133 µs | 291 µs | 3.42 ms | 3.14 ms |
| 2-of-2 session, end to end | 0.87 ms | 1.72 ms | 19.8 ms | 19.6 ms |

P-384 and P-521 run about 11× slower than k256, the like-for-like baseline: all
three are RustCrypto curves. Against libsecp256k1 they are 19–26× slower. The
session row covers both signers' nonces and partial signatures, aggregation,
and verifying the result (`aggregate_and_verify` in
`musig2/benches/protocol.rs`). Signers hold a `Keypair`, so the public key is
derived once, not per signature.

Criterion, one pinned core of a shared Xeon Platinum 8375C, rustc 1.100,
2026-12-18; RustCrypto curves on the 0.14 line. The libsecp256k1 column is from
2026-12-09; that backend did not change.

## Run

```bash
cd musig2
cargo test --features rand                                    # secp256k1
for f in k256 p384 p521; do cargo test --no-default-features --features $f,rand --lib --tests; done
python3 -I reference/suites.py --check                        # regenerate the suite vectors
cargo bench --features rand                                   # secp256k1 (libsecp256k1)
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
