# P-521: libp521 draft 4

On P-521 the crate's API runs the libp521 draft 4 scheme (profile
`libp521/v4`): Schnorr signatures, adaptor signatures and MuSig2 over
P-521, as drafted in
[Exploring P-521 for Bitcoin](https://delvingbitcoin.org/t/exploring-p-521-for-bitcoin-bip-32-schnorr-and-musig2/3723)
and implemented in Go by [libp521](https://github.com/Roasbeef/libp521)
(branch `codex/packed66`, spec `docs/wiki/specs/packed.md`).

It replaces the earlier BIP-327-shaped suite `PQMuSig2-P521-SHAKE256-v0`. The
functions are the same as on secp256k1: `KeyAggContext`, `SecNonce`,
`FirstRound`, `sign_partial`, `aggregate_partial_signatures`, `sign_solo`,
`verify_single` and the `adaptor` module. On P-521 they compute what libp521
specifies, below.

With the experimental `p521-short-challenge` feature the crate runs libp521
Draft 5 instead ([below](#draft-5-256-bit-challenge-experimental)).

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
  `with_tweak(t, true)` returns `TweakError`.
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

## Draft 5: 256-bit challenge (experimental)

`--features p521-short-challenge` replaces Draft 4 with libp521 Draft 5
(profile `libp521/v5`, libp521 commit
[7e50470](https://github.com/Roasbeef/libp521/tree/7e5047059d3e74c72c6b2e7e0d2bc7379571faba)).
It differs from Draft 4 in two places only:

- **Profile ID.** Every draw frames `F("libp521/v5")` instead of
  `F("libp521/v4")`, so keys aggregate, nonces derive and signatures verify
  differently. Nothing crosses between the drafts.
- **Challenge.** `e = int(D(32, "schnorr/challenge", C(R), C(Q), m))`, a
  256-bit integer used unreduced (it is below `n`). Every other draw, `b`,
  the key weights and the nonces, stays `D(66, …)` reduced mod n.

Sizes, encodings and the API are unchanged. `musig2::ciphersuite::ID` is
`libp521/v5` and `musig2::ciphersuite::CHALLENGE_BYTES` is 32.
`tests/libp521_vectors.rs` replays libp521's `testdata/short256` vectors
(Schnorr, adaptor, session, preprocess, tweaked) byte for byte under this
feature, and the Draft 4 `packed66` vectors without it. Where the short challenge pays:

- **Single Schnorr verification** computes `e·Q` as its own wNAF, which skips
  the leading zero digits: 1.16 ms under Draft 4, 0.66 ms under Draft 5 on
  P-521 in one Criterion run, 1.40 ms and 0.90 ms in the benchmark matrix,
  with no code of its own.
- **One-session batch verification** factors the session's `b` and `e` out of
  the combination, `(Σρ_i s_i)G = X + b·Y ± e·Z` with `X = Σρ_i R1_i`,
  `Y = Σρ_i R2_i`, `Z = Σρ_i A_i`, so every per-signer scalar is a 256-bit
  weight. This holds under both drafts: 100 signers verify in about 36 ms,
  against 161 ms with a shared context and 273 ms share by share
  ([BENCHMARK-MATRIX.md](BENCHMARK-MATRIX.md)). With the challenge applied
  to `Z` only once, Draft 5 adds nothing measurable here.
- **A single partial signature** gains only additions: its `e·A_i` term
  shares the doublings of the full-width `b·R2` term.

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

A `CompactSignature` holds R as unchecked bytes, so its `to_packed131` returns
`None` for a non-canonical R header, and its decoders (draft 4 and packed)
check R's header but not that R is on the curve. Parse with `LiftedSignature`
where every field must be validated. Expected 131-byte encodings of the
Schnorr and MuSig2 vectors, computed independently from the layout, are in
the conformance test.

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

It also checks packed decoding (parity flip, spare bits, x = p, SEC1 input,
all-zero bytes as the finite point x = 0), the roster rules, the refusal of
x-only tweaks, that signatures keep an odd-Y `R`, and the three session rules
below: an infinite aggregate nonce, duplicate nonce pairs and a changed message
are rejected. The expected outputs are embedded in the test, not copied as files,
because libp521 carries no licence. HD derivation (`hd.txt`) is not
implemented.

## Where the crate departs from libp521

These come from keeping BIP-327's API. None affects an honest session.

- **No secret key, no nonce.** libp521 derives nonces from `S(d)`.
  `SecNonceBuilder` therefore starts only from a secret key
  (`from_seckey`; BIP-327's `from_pubkey` and `SecNonce::build_with_pubkey`
  are removed), and `FirstRound::new` returns `RoundSetupError::MissingSecretKey` if the
  spices carry none.
- **Extra inputs are salted into `fresh`.** libp521's NonceGen has no slot
  for them, or for an aggregate key given without the roster
  (`with_aggregated_pubkey`). Dropping them would let a seed reused across
  sessions, salted per session, repeat a nonce and leak the key. So when
  either is present, `fresh = D(32, "pqmusig2/nonce/salt", seed, [C(Q)],
  extra...)`. With neither, `fresh` is the seed and the output is libp521's.
  `FirstRound` always adds the signer index, so its nonces are salted too.
- **A message given without the roster is salted into `fresh` too.** libp521
  hashes the message only in the known-roster mode (`with_key_agg_ctx`).
  `SecNonce::generate` and a builder with `with_message` alone run the early
  mode, which has no message field, so the message used to be dropped. Now
  `fresh = D(32, "pqmusig2/nonce/salt/message", seed, C(Q), m, extra...)`,
  with an empty `C(Q)` field when no aggregate key was given.
- **Message binding is enforced by `FirstRound` only.** A `FirstRound` whose
  spices carry a message refuses to sign another (`SigningError::MessageMismatch`),
  as libp521 does. The functional API cannot check: a `SecNonce` does not
  record the message it was generated for, and its encoding has no room for
  one. Callers of `sign_partial` must pass the same message themselves.
- **Duplicate nonce pairs are rejected by `FirstRound` only.**
  `receive_nonce` refuses a pair another occupied slot already holds,
  including our own (`ContributionFaultReason::DuplicateNonce`); the same pair
  again in the same slot stays a no-op. `AggNonce::sum` over raw nonces does
  not check.
- **Infinity can still be serialized.** As libp521 requires, 66 zero bytes
  decode as the finite point x = 0, and signing, partial verification and
  aggregation reject an aggregate nonce with `U`, `V` or `R` at infinity
  (`SigningError::InvalidAggregatedNonce`) instead of substituting `G` as
  BIP-327 does. The crate's `MaybePoint::Infinity` still serializes as 66 zero
  bytes, which then decode as that finite point: infinity has no encoding.
  `AggNonce` does not use it. It writes an infinite column as the header byte
  `0x7E` and 65 zero bytes, which no point decoder accepts and only
  `AggNonce::from_bytes` reads back, as infinity. The receiver then sees the
  nonce the aggregator saw and rejects it. This marker is the crate's, not
  libp521's.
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

- **Constant time.** There is no constant-time audit. A statistical timing
  test found no leak in the reductions, nonce generation or solo signing on
  x86-64 (ADVERSARIAL.md #7); MuSig2 partial signing and adaptor signing are
  not yet measured.
- **The signature size.** The default encoding follows libp521 draft 4, 132
  bytes. The experimental 131-byte encoding above implements the bit-packing
  layout proposed by Osuntokun on Delving Bitcoin; a final encoding is
  still to be specified.
- **The 256-bit challenge** Wuille proposes in the same thread is
  implemented as Draft 5 above. The [paper](paper/MuSig2-P521.pdf) gives
  an AOMDL reduction for untweaked MuSig2 with this challenge, under ideal
  nonces in the AGM and ROM. Tweaks, adaptor signatures, concrete NonceGen
  and byte-level parsing remain outside that analysis.
- **Security proofs.** libp521's Lean proofs cover Schnorr unforgeability in an
  ideal-XOF model, and a MuSig2 game for an untweaked roster known at nonce
  generation. None of that transfers to this crate, which is checked only
  against the vectors.
