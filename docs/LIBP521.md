# libp521 draft 4

`musig2::libp521` implements Schnorr signatures, adaptor signatures and
MuSig2 over P-521 as the libp521 draft 4 specification defines them, profile
`libp521/v4`. This is the scheme proposed for the P-521 key type in
[Waystone](https://delvingbitcoin.org/t/waystone-bitcoin-cryptography-upgrade-proposal/3789),
drafted in
[Exploring P-521 for Bitcoin](https://delvingbitcoin.org/t/exploring-p-521-for-bitcoin-bip-32-schnorr-and-musig2/3723)
and implemented in Go by [libp521](https://github.com/Roasbeef/libp521)
(branch `codex/packed66`, spec `docs/wiki/specs/packed.md`).

The module exists only in the `p521` build. It does not replace the crate's
generic API, which on P-521 still runs the BIP-327-shaped suite
`PQMuSig2-P521-SHAKE256-v0` (see [CIPHERSUITES.md](CIPHERSUITES.md)). The two
schemes are incompatible: different encodings, hashes and key aggregation.

## What differs from the generic P-521 suite

| | `PQMuSig2-P521-SHAKE256-v0` | `libp521/v4` |
|---|---|---|
| Public key | x-only, 66 B | packed, 66 B: x with y's parity in bit 527 |
| Parity handling | BIP-327 `g`/`gacc` tracking, even-y negation | none; keys and nonces keep their sign |
| Hash | RFC 9380 `expand_message_xof`, 98 B before reduction | SHAKE256 over a length-framed transcript, 66 B before reduction |
| KeyAgg weight one | the second distinct key | the key at roster index 1 |
| KeyAgg list hash | one tagged hash over the keys | `D(64, "musig/list", roster)`, the roster as one field |
| Tweaks | x-only and plain | plain (additive) only |
| Nonce generation | BIP-327 NonceGen | three modes: message known, message deferred, early reservation |
| Public nonce pair | 134 B (two SEC1 points) | 132 B (two packed points) |
| Signature | `x(R) ‖ s`, 132 B | `C(R) ‖ S(s)`, 132 B |
| Adaptor nonce | ordinary nonce | `schnorr/adaptor/nonce`, binding `C(T)` |

Waystone states P-521 signatures as 131 bytes. The draft, and this module, use
132; Wuille has proposed bit-packing to 131, and no packed layout is specified
yet.

## Conformance

`tests/libp521_vectors.rs` replays every protocol vector in libp521's
`testdata/packed66` at commit `74aa5e1`, byte for byte:

- `shake256.txt`: Schnorr, secret 3, aux 4, message `libp521`.
- `adaptor.txt`: pre-signatures under adaptor secrets 5 and 7, both parities of
  R, completion and extraction.
- `session.txt`: two signers, message known at nonce generation.
- `preprocess.txt`: the message deferred to signing.
- `tweaked.txt`: tweaks 7 and 11, one signer reserving early and the other
  knowing the message.

The expected outputs are embedded in the test, not copied as files: libp521
carries no licence. The test also checks rejection of non-canonical points and
scalars, roster rules, and nonce misuse. The HD derivation (`hd.txt`) and batch
verification are not implemented.

## Performance

Criterion, one pinned core of a Xeon Platinum 8375C, `cargo bench
--no-default-features --features p521,rand --bench libp521`:

| | Median |
|---|---:|
| Sign | 3.82 ms |
| Verify | 1.88 ms |
| Key aggregation, 2 keys | 1.85 ms |
| 2-of-2 session, end to end | 24.9 ms |

Signing derives the public key and verifies its own result before returning,
as the spec requires, so it costs about two verifications. Arithmetic is
RustCrypto's `p521`, the same as the generic suite. Wuille's preliminary
libsecp256k1-style C figures (Zen 5) are 33.8 µs to sign and 73.4 µs to verify,
so most of the cost here is the arithmetic library.

## Not covered

- **Constant time.** As for the generic P-521 path (ADVERSARIAL.md #7), no
  constant-time audit has been done. Reduction uses `crypto-bigint`'s `rem`,
  documented as constant-time in the dividend. Hash transcripts that contain
  secret inputs are built in heap buffers that are not zeroized.
- **MuSig2 adaptor signatures.** The spec defines single-signer adaptor
  signatures only, and so does this module. The binding hash does not include
  an adaptor point.
- **State.** `SecNonce` is not `Clone`, is consumed by signing and zeroizes its
  scalars on drop. As in libp521, nothing protects against restoring a snapshot
  or repeating the random input. An early reservation does not bind the roster:
  signers must authenticate the roster and agree on the key before signing.
- **Security proofs.** libp521's Lean proofs cover Schnorr unforgeability in an
  ideal-XOF model; the MuSig2 game assumes an untweaked roster known at nonce
  generation. None of that transfers to this port, which is checked only
  against the vectors.
