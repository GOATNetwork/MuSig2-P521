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
`verify_single` and the `adaptor` module. On P-521 they compute what libp521
specifies, below.

## What P-521 computes

All of it is libp521 draft 4; the crate adds nothing of its own here.

- **Points** are packed into 66 bytes, `C(P) = BE66(x + 2^527 (y mod 2))`.
  Keys, nonces and `R` keep their sign: nothing is negated to even Y.
- **Hashing.** `D(L, tag, parts) = SHAKE256(F("libp521/v4") ‖ F("SHAKE256") ‖
  F(tag) ‖ U64(L) ‖ F(part)…)`, with `F(x) = U64(len(x)) ‖ x`. `H` is
  `D(66, …)` reduced mod n.
- **Key aggregation.** `L = D(64, "musig/list", C(P_1) ‖ … ‖ C(P_u))`. The key
  at index 1 has weight one; every other key has weight
  `H("musig/weight", L, C(P_i))`. Rosters of fewer than two keys, or with a
  repeated key, are rejected.
- **Tweaks** are additive. libp521 has no x-only tweak, so
  `with_xonly_tweak` returns `TweakError`.
- **Nonce binding.** `b = H("musig/binding", C(U), C(V), C(Q), m)`, where
  `U` and `V` are the aggregate nonce points.
- **Challenge.** `e = H("schnorr/challenge", C(R), C(Q), m)`.
- **Solo signing.** `k = H("schnorr/nonce", S(d) ⊕ D(66, "schnorr/aux", aux),
  C(P), m)`; an adaptor pre-signature uses `"schnorr/adaptor/nonce"` and also
  binds `C(T)`.
- **Sizes.** Public key 66 B, signature `C(R) ‖ S(s)` 132 B, public nonce
  132 B, partial signature 66 B, nonce seed 32 B.

The crate's API keeps its BIP-327 tag names; on P-521 they map to libp521's
(`KeyAgg list` to `musig/list`, `KeyAgg coefficient` to `musig/weight`,
`MuSig/noncecoef` to `musig/binding`, `BIP0340/*` to `schnorr/*`). A
[`TaggedHash`](../musig2/src/ciphersuite.rs) field is one frame, so
`update(a).update(b)` hashes `F(a) ‖ F(b)`.

### NonceGen

`SecNonceBuilder` picks libp521's mode from what it is given:

| Builder input | Mode | Fields | Tags |
|---|---|---|---|
| `with_key_agg_ctx` and `with_message` | message known | `fresh, S(d), C(P), L, C(Q), m` | `musig/nonce1`, `musig/nonce2` |
| `with_key_agg_ctx` only | message deferred | `fresh, S(d), C(P), L, C(Q)` | `musig/pre/nonce1`, `musig/pre/nonce2` |
| neither | early reservation | `fresh, S(d), C(P)` | `musig/early/nonce1`, `musig/early/nonce2` |

`Q` is the tweaked aggregate key, and `L` the roster digest. `FirstRound::new`
uses `with_key_agg_ctx`. A `NonceSeed` is 32 bytes on P-521.

### Experimental: 131-byte signatures

`CompactSignature::to_packed131` / `from_packed131` (and the same on
`LiftedSignature`) encode a signature in 131 bytes, as proposed in the
[Delving thread](https://delvingbitcoin.org/t/exploring-p-521-for-bitcoin-bip-32-schnorr-and-musig2/3723/15):
the leading bytes of `C(R)` and `S(s)` merge into one, `y00000sx`, where bit 7
is R's Y parity, bit 1 the top bit of `s` and bit 0 the top bit of R's X. The
five bits between must be zero, so the encoding is canonical. It is not in
libp521 draft 4, which keeps 132 bytes; the default encoding here is draft 4's.
The signature and its verification do not change.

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
