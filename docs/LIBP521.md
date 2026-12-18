# P-521: libp521 draft 4

On P-521 the crate's API runs the libp521 draft 4 scheme (profile
`libp521/v4`): Schnorr signatures, adaptor signatures and MuSig2 as proposed
for the P-521 key type in
[Waystone](https://delvingbitcoin.org/t/waystone-bitcoin-cryptography-upgrade-proposal/3789),
drafted in
[Exploring P-521 for Bitcoin](https://delvingbitcoin.org/t/exploring-p-521-for-bitcoin-bip-32-schnorr-and-musig2/3723)
and implemented in Go by [libp521](https://github.com/Roasbeef/libp521)
(branch `codex/packed66`, spec `docs/wiki/specs/packed.md`).

It replaces the earlier BIP-327-shaped suite `PQMuSig2-P521-SHAKE256-v0`. The
functions are the same as on secp256k1: `KeyAggContext`, `SecNonce`,
`FirstRound`, `sign_partial`, `aggregate_partial_signatures`, `sign_solo`,
`verify_single` and the `adaptor` module. What they compute differs.

## What P-521 does differently

| | secp256k1 (BIP-327) | P-521 (libp521 draft 4) |
|---|---|---|
| Point encoding | SEC1 compressed, 33 B; x-only, 32 B | packed, 66 B: `BE(x + 2^527 (y mod 2))` |
| Parity | keys and `R` normalised to even Y; `gacc` tracking | none: keys, nonces and `R` keep their sign |
| Hash | BIP-340 tagged SHA-256 | SHAKE256 over `F("libp521/v4") ‖ F("SHAKE256") ‖ F(tag) ‖ U64(L) ‖ F(field)…` |
| Scalar hash | 32 B mod n | 66 B mod n |
| KeyAgg list | `H(KeyAgg list, pk_1 ‖ … ‖ pk_u)`, 32 B | `D(64, musig/list, pk_1 ‖ … ‖ pk_u)` |
| KeyAgg weight one | the second distinct key | the key at index 1; duplicate keys and single-key rosters rejected |
| Tweaks | plain and x-only | plain only; x-only returns `TweakError` |
| NonceGen | BIP-327, 32-byte `rand'` | three modes, 32-byte `fresh` (below) |
| Challenge | `H(BIP0340/challenge, x(R), x(Q), m)` | `H(schnorr/challenge, C(R), C(Q), m)` |
| Signature | `x(R) ‖ s`, 64 B | `C(R) ‖ s`, 132 B |
| Public nonce | 66 B | 132 B |

The tags map one to one: `KeyAgg coefficient` is `musig/weight`,
`MuSig/noncecoef` is `musig/binding`, and the `BIP0340/*` tags are
`schnorr/aux`, `schnorr/nonce` and `schnorr/challenge`. A
[`TaggedHash`](../musig2/src/ciphersuite.rs) field is one frame, so
`update(a).update(b)` hashes `F(a) ‖ F(b)` on P-521 and `a ‖ b` elsewhere.

### NonceGen

`SecNonceBuilder` picks libp521's mode from what it is given:

| Builder input | Mode | Fields | Tags |
|---|---|---|---|
| `with_key_agg_ctx` and `with_message` | message known | `fresh, S(d), C(P), L, C(Q), m` | `musig/nonce1`, `musig/nonce2` |
| `with_key_agg_ctx` only | message deferred | `fresh, S(d), C(P), L, C(Q)` | `musig/pre/nonce1`, `musig/pre/nonce2` |
| neither | early reservation | `fresh, S(d), C(P)` | `musig/early/nonce1`, `musig/early/nonce2` |

`Q` is the tweaked aggregate key, and `L` the roster digest. `FirstRound::new`
uses `with_key_agg_ctx`. A `NonceSeed` is 32 bytes on P-521.

## Conformance

[`musig2/tests/libp521_vectors.rs`](../musig2/tests/libp521_vectors.rs)
replays every protocol vector in libp521's `testdata/packed66` at commit
`74aa5e1` through the public API, byte for byte:

- Schnorr: secret 3, aux 4, message `libp521`.
- Adaptor: pre-signatures under adaptor secrets 5 and 7, covering both
  parities of R, completion and extraction.
- Sessions: two signers with the message known (`session.txt`), deferred
  (`preprocess.txt`), and with tweaks 7 and 11 where one signer reserves
  early (`tweaked.txt`).

It also checks packed decoding (parity flip, spare bits, x = p, SEC1 input),
the roster rules, the refusal of x-only tweaks, and that signatures keep an
odd-Y `R`. The expected outputs are embedded in the test, not copied as files,
because libp521 carries no licence. HD derivation (`hd.txt`) is not
implemented.

## Where the crate departs from libp521

These come from keeping BIP-327's API. None affects an honest session.

- **No secret key, no nonce.** libp521 derives nonces from `S(d)`.
  `SecNonceBuilder::build` panics on P-521 without a secret key, and
  `FirstRound::new` returns `RoundSetupError::MissingSecretKey` if the
  spices carry none.
- **Extra inputs are salted into `fresh`.** libp521's NonceGen has no slot
  for them, or for an aggregate key given without the roster
  (`with_aggregated_pubkey`). Dropping them would let a seed reused across
  sessions, salted per session, repeat a nonce and leak the key. So when
  either is present, `fresh = D(32, "pqmusig2/nonce/salt", seed, [C(Q)],
  extra...)`. With neither, `fresh` is the seed and the output is libp521's.
  `FirstRound` always adds the signer index, so its nonces are salted too.
- **Message binding is not enforced.** libp521 refuses to sign a message
  other than the one a nonce was generated for. Here, as on secp256k1, the
  caller supplies the message at signing.
- **Infinity.** libp521 rejects an aggregate nonce `U` or `V`, or a final
  `R`, at infinity. This crate keeps BIP-327's handling: an infinite `R`
  becomes `G`, and an infinite point serializes as 66 zero bytes. In libp521
  those bytes are the valid point with x = 0, so the two disagree only on
  inputs a malicious signer constructs.
- **Zero nonces become one**, as elsewhere in the crate, where libp521
  rejects them. The probability is 2^-521.
- **Single-signer signing does not verify itself.** libp521's `Sign` checks
  its output before returning it.
- **`AdaptorSignature` carries `kG`, not `kG + T`.** libp521's 132-byte
  pre-signature carries `C(kG + T) ‖ s'`. Both describe the same pre-signature,
  and the vector test converts one to the other. The crate's own adaptor
  encoding is `C(kG) ‖ s'`.
- **MuSig2 adaptor signatures go beyond the spec.** libp521 defines adaptor
  signatures for one signer only. The crate's MuSig2 adaptor path uses
  libp521's hashes and encodings with the BIP-327 construction, and
  `R + T` in the challenge. Like libp521's binding hash, the nonce
  coefficient does not include `T` (ADVERSARIAL.md #16).
- **Batch verification** checks the same equation with the crate's own
  weights, not libp521's.

## Not covered

- **Constant time.** As before, the P-521 path has no constant-time audit
  (ADVERSARIAL.md #7). Reduction uses `crypto-bigint`'s `rem`, documented as
  constant-time in the dividend.
- **The signature size.** Waystone states P-521 signatures as 131 bytes.
  libp521's draft, and this crate, use 132. Wuille has proposed bit-packing to
  131, and no packed layout is specified yet.
- **Security proofs.** libp521's Lean proofs cover Schnorr unforgeability in an
  ideal-XOF model, and a MuSig2 game for an untweaked roster known at nonce
  generation. None of that transfers to this crate, which is checked only
  against the vectors.
