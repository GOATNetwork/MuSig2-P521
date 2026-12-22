# Adversarial record

Every defect found in this fork, how it was found, what it does and does not
enable, and its status. Written to be published alongside the code.

The purpose is not to make the fork look careful. It is so that anyone who
builds on it knows exactly what they are inheriting, including the things that
are still broken.

Severity is stated in terms of **what an attacker gains**, not in terms of how
ugly the code is. A defect that breaks interoperability is not a security hole,
and calling it one trains readers to ignore the record. A defect that narrows a
nonce range is.

## Scope today

The repository now builds one scheme: MuSig2 over P-521 as libp521 specifies it
(draft 4 by default, draft 5 with `p521-short-challenge`). Entries 1 to 18 were
written while the fork had four backends: secp256k1 through `secp256k1` and
`k256`, P-384 and P-521. The other three backends were removed on 2026-12-20,
and with them the code several entries point at:

- `hasher_for_order`, the `Hasher` types and `sufficient_for` (entries 1, 3
  and 10). Every hash is now libp521's framed SHAKE256, in
  `musig2/src/ciphersuite.rs`.
- the taproot tweaks (entry 4) and the `deterministic` module (entry 17).
- the BIP-327 and BIP-340 vectors, the P-384 suite vectors and the Python
  reference that produced them.
- the per-backend files `secp/src/backend/*.rs`; the P-521 backend is
  `secp/src/backend.rs`.

Those entries are kept as the history of how the code got here. Each ends with
a **Today** line where its status names something that no longer exists. A
status of "fixed" on such an entry means the defect was fixed while the code
existed, not that the fix can be found in the tree. Entries 19 to 25 were found
in the P-521-only code and describe it as it is.

---

## Summary

| # | Defect | Class | Exploitable? | Status |
|---|---|---|---|---|
| 1 | `hash_pubkeys` hardcoded to SHA-256 | conformance | no | **fixed** |
| 2 | nonce length prefixes hardcoded 33/32 | conformance | no | **fixed** |
| 3 | `hasher_for_order` is a binary switch | conformance | no | **fixed** |
| 4 | taproot tweak exposed on wide curves | API hazard | no | **fixed** |
| 5 | hardcoded widths in wire serialization | correctness | no | **fixed** |
| 6 | P-521 points serialized uncompressed | correctness | no | **fixed** |
| 7 | P-521 reduction not constant-time-audited | assurance | none found in measurement | measured; needs a code audit |
| 8 | No adversarial testing beyond happy path | assurance | unknown | partly addressed; rogue-key, invalid-curve and fuzz tests still missing |
| 9 | `Scalar::reduce_from` panics on wide curves | correctness | panic on a chosen input | **fixed** |
| 10 | `sufficient_for` ignored a fixed hasher's width | API hazard | no | **fixed** |
| 11 | secret nonce not bound to the signer's key | protocol | forgery, under conditions | **fixed** |
| 12 | nonce generation encoded absent inputs differently | conformance | no | **fixed** |
| 13 | zero `secp256k1::Scalar` panicked on conversion | correctness | panic on a chosen input | **fixed** |
| 14 | zero tweaks refused | conformance | no | **fixed** |
| 15 | empty key set panicked | correctness | panic on a caller's input | **fixed** |
| 16 | adaptor point not bound into the nonce coefficient | protocol | forgery, if the adaptor point is chosen late | open; mitigated in the round API |
| 17 | RFC 6979 signing panicked on wide curves | correctness | no | **fixed** |
| 18 | `secp` formatting and encodings fixed at secp256k1 widths | correctness | no | **fixed** |
| 19 | binding hash read before rejecting an infinite nonce column | conformance | no | **fixed** |
| 20 | adapted nonce at infinity reached the challenge hash | protocol | forged adaptor pre-signature, without the key | **fixed** |
| 21 | message dropped from the nonce outside the known-roster mode | protocol | key recovery, if a nonce seed repeats | **fixed** |
| 22 | `SecondRound::finalize` returned an invalid signature on an adaptor session | correctness | no | **fixed** |
| 23 | nonce builder constructors panicked without a secret key | correctness | panic on a caller's input | **fixed** |
| 24 | `reveal_secret` returned a value for an unrelated adaptor signature | correctness | no | **fixed** |
| 25 | decoders accepted or produced a different object: `KeyAggContext` parity bit, `AggNonce` infinity | correctness | no | **fixed** |

None of 1–6, 9, 10, 12–15, 17–19 or 22–25 is a key-recovery or nonce-leak
defect. That is a claim, not a hope, and each entry below states the
reasoning. Defects 11, 16 and 20 are forgery-class under the conditions their
entries state, and 21 is a nonce-reuse hazard under the condition its entry
states.

Defects 5 and 6 were found *after* the first draft of this record, by writing
tests rather than by reading code. That is worth stating plainly: the record
was not complete when written, and the gaps were in the same defect class as
the ones already recorded.

Defects 9 and 10 were found in a review on 2026-12-09, along with a regression
in the fix for defect 4. The record was incomplete a second time.

Defects 11 to 16 were found the same day by checking the fork against every
published MuSig2 bug and the official BIP-327 test vectors. Upstream had fixed
11 to 14 after the 0.1.1 release this fork is based on; 15 and 16 are present
upstream too.

Defect 17 was found the same day, while moving the hash call sites onto the
ciphersuites.

Defect 18 was found the same day, when a test that formats a public key with
`{:?}` panicked on P-384.

Defect 19 was found on 2026-12-21, checking the code against the paper's
security experiment. Defects 20 to 25 were found in a review of the
P-521-only tree and fixed on 2026-12-22, each confirmed with a failing test
before it was fixed.
Five of the six are BIP-340 or BIP-327 behaviour that libp521 does not have and
the port left in place.

---

## 1. `hash_pubkeys` is hardcoded to SHA-256

**Location** `musig2/src/key_agg.rs:494`

Code snippets throughout this document show the defective code as found, not the
current state. Each entry ends with its status. Line numbers refer to the tree
at the time the defect was recorded and have shifted since the fixes.

```rust
fn hash_pubkeys<P: std::borrow::Borrow<Point>>(ordered_pubkeys: &[P]) -> [u8; 32] {
    let mut state = crate::hash::TaggedHashState::new(
        crate::hash::Sha256Hasher,   // <- not hasher_for_order
        crate::hash::tags::KEYAGG_LIST,
        32,
    );
```

Every other protocol hash goes through `hasher_for_order(order_bits())`. This
one does not. On P-384 and P-521 the key-aggregation list hash is 32 bytes
against a 384- or 521-bit order.

**What it does not enable.** The PuTTY failure (CVE-2024-31497) is a *nonce*
drawn from a range narrower than the modulus, which leaks the key across
sessions. This is not that. The list hash feeds the key-aggregation coefficient:

```
coeff = Reduce_n( H_wide( H_256(pk_list) || pk ) )
```

The outer hash is wide (`widths::HASH`, correct). Only the inner list binding is
32 bytes. Exploiting it requires a SHA-256 collision, which costs 2^128
operations regardless of curve width. The curve being wider does not weaken
SHA-256.

**What it does break.** Domain separation. On secp256k1 this hash is exactly as
wide as the modulus and the construction is coherent. On P-384/P-521 a 32-byte
digest is doing a job it was never sized for, and the scheme is no longer
BIP-327-shaped in a way that can be stated precisely. Two implementations of
"musig2 on P-521" would disagree here.

**Status** fixed. `hash_pubkeys` now returns `Vec<u8>` at `widths::HASH` and
routes through `hasher_for_order`. Every aggregate key on P-384 and P-521
changes as a result; secp256k1 is unchanged.

**Today** `hash_pubkeys` is libp521's list hash: 64 bytes of framed SHAKE256
over the concatenated packed keys, under the tag `musig/list`.

---

## 2. Nonce length prefixes are hardcoded

**Location** `musig2/src/nonces.rs:377,385`

```rust
Some(pubkey) => {
    nonce_input.extend_from_slice(&[33]); // individual pubkey len
    nonce_input.extend_from_slice(&pubkey.serialize());
}
...
Some(aggregated_pubkey) => {
    nonce_input.extend_from_slice(&[32]); // aggregated pubkey len
    nonce_input.extend_from_slice(&aggregated_pubkey.serialize_xonly());
}
```

`Point::serialize` returns `[u8; 33]` on secp256k1, `[u8; 49]` on P-384 and
`[u8; 133]` on P-521. The prefix claims 33 bytes follow when 49 or 133 do.

**How it was found.** Reading the code for the party-count tests. The nonce
still varies correctly with the pubkey, so no test caught it: a test asserting
"distinct pubkeys give distinct nonces" passes, because the point bytes are
hashed regardless of what the length byte says.

**What it does not enable.** The prefix is part of the hashed input. A wrong
length does not create a collision — two distinct pubkey values still produce
two distinct digests. There is no ambiguity an attacker can exploit, because
the encoding is never parsed back; it is only hashed.

**What it does break.** Self-description. The nonce binding is no longer
BIP-327-shaped. Anyone implementing the same scheme from the specification would
encode different bytes and derive different nonces.

**Status** fixed. Both prefixes now derive from the serialized length. Nonce
derivation on P-384 and P-521 changes; secp256k1 is unchanged, because its
point widths already matched the constants.

**Today** nonce generation is libp521's NonceGen. Its framing writes every
field's length as a 64-bit prefix taken from the field itself, so there is no
width constant left to get wrong.

---

## 3. `hasher_for_order` is a binary switch

**Location** `musig2/src/hash.rs:178`

```rust
pub fn hasher_for_order(order_bits: usize) -> BoxedHasher {
    if order_bits <= 256 {
        Box::new(Sha256Hasher)
    } else {
        Box::new(Shake256Hasher)
    }
}
```

**This is not a weakness.** P-384 gets SHAKE256 at 48 bytes, which is *wider*
than SHA-384's 384 bits. P-521 gets 66 bytes against a 521-bit order. Both
cover the modulus. The PuTTY condition — a digest narrower than the order — is
never reached on any backend in this fork.

**What it is.** A conformance gap. FIPS 186-5 and RFC 7518 name SHA-384 as the
pairing for P-384, and it is an exact fit. The fork opts out of the approved
pairing for no reason, because the selection function has two branches and
neither is SHA-384.

It is recorded here because a reader comparing this fork against a FIPS-mode
implementation will find a difference, and deserves to know it was a choice
rather than an oversight discovered later.

**Status** fixed. `Sha384Hasher` and `Sha512Hasher` added; `hasher_for_order`
now prefers the narrowest approved SHA-2 hash that covers the order and falls
back to SHAKE256 only when no fixed-output hash reaches. P-384 selects SHA-384;
P-521 still selects SHAKE256, because SHA-512 at 64 bytes would leave the top
9 bits unreachable.

`p384_selects_sha384` replaced `p384_selects_shake256`, and
`sha512_is_never_selected_for_p521` pins the CVE-2024-31497 boundary.

**Superseded** on 2026-12-09. The protocol no longer selects through
`hasher_for_order`; every protocol hash goes through the per-curve ciphersuites
in `docs/CIPHERSUITES.md`. P-384 still hashes with SHA-384, now as RFC 9380
`expand_message_xmd`, and P-521 with SHAKE256 as `expand_message_xof`. Under
RFC 9380 the 64-byte argument against SHA-512 no longer applies, because the
expander reaches any length; the P-521 choice is recorded there as a choice.

**Today** there is nothing to select: P-521 is the only curve and every hash is
libp521's framed SHAKE256. `hasher_for_order` and the tests named above are
gone. `docs/CIPHERSUITES.md` is kept as a record of the multi-curve suites.

---

## 4. The taproot tweak is exposed on wide curves

**Location** `musig2/src/key_agg.rs:305,331`

`with_taproot_tweak` and `with_unspendable_taproot_tweak` are ungated. They are
available under `p384` and `p521`, where they are meaningless: BIP-341 taproot
spend paths are defined over secp256k1 only.

**What it enables.** Nothing cryptographically. Calling it on P-521 produces a
tweaked key that no Bitcoin consensus rule will recognise.

**What it is.** An API hazard. A caller who ported secp256k1 code to P-521 gets
a compile success and a semantically void result. The failure is silent.

**Status** fixed, then corrected. The first fix gated both on
`#[cfg(feature = "secp256k1")]`, which names a backend rather than the curve. It
removed them from the `k256` backend, which is also secp256k1, and the `k256`
build's own unit tests stopped compiling. They are now gated on
`not(any(feature = "p384", feature = "p521"))`: both secp256k1 backends keep
them, and a port to a wide curve fails to compile rather than succeeding into a
void tweak.

**Today** the taproot tweaks are removed. libp521 has plain additive tweaks
only: `with_tweak(t, true)`, the x-only form, returns `TweakError`.

---

## 5. Hardcoded widths in wire serialization

**Location** `musig2/src/nonces.rs` and `src/signature.rs`

A class, not a single site. Four separate places hardcoded secp256k1's widths
in the encode/decode paths:

| Site | Was | Should be |
|---|---|---|
| `SecNonce::to_bytes` | offsets `..32` / `32..` | `SEC_NONCE_SIZE / 2` |
| `SecNonce::from_bytes` | lengths `64`, `97` | derived |
| `AggNonce::to_bytes` | offset `33` | `PUB_NONCE_SIZE / 2` |
| `AdaptorSignature` | `[u8; 65]`, offset `33` | `SCALAR + 1 + SCALAR` |

`SecNonce::to_bytes` panicked on P-384 with:

```
copy_from_slice: source slice length (48) does not match destination (32)
```

**How it was found.** Not by reading code. A scratch program printed a nonce and
panicked inside `PubNonce::to_bytes`. That led to `tests/wire_roundtrip.rs`,
which round-trips every fixed-length wire type and sweeps the rest.

**Why nothing caught it earlier.** The protocol never serializes these types
within a process — `PubNonce` and friends are passed by value — so the paths
were simply unexercised. They are only needed at a network boundary, and this
fork has no network boundary.

**What it does not enable.** Nothing. A panic is not a vulnerability; it is a
loud failure. The dangerous variant of this defect is one that silently produces
wrong output rather than panicking, and these all panicked.

**Status** fixed. `tests/wire_roundtrip.rs` now asserts the invariant
`serialize().len() == 1 + SCALAR` for points, and round-trips every type.

**Today** the invariant is `serialize().len() == widths::POINT`, 66 bytes, the
same as a scalar: libp521's packed form has no separate tag byte.

---

## 6. P-521 points serialized uncompressed

**Location** `secp/src/backend/p521.rs`

`Point::serialize` returned `[u8; 133]` on P-521, the crate's uncompressed
default. Every other backend returns a compressed point: secp256k1 gives 33 =
1 + 32, P-384 gives 49 = 1 + 48.

That broke the invariant `serialize().len() == 1 + SCALAR`, which
`PUB_NONCE_SIZE = 2 * (1 + SCALAR)` depends on. The consequence was the
`PubNonce::to_bytes` panic in defect 5.

**The connection to the corrected claim.** This fork previously asserted that
P-521 "has no point compression" and used that to justify the 133-byte form.
The claim was wrong — p = 2^521 - 1 is 3 mod 4, so compression works — and the
wrong claim had a real cost: it rationalised a serialization width that broke
the codebase's own invariant.

A false belief about a curve is not a harmless error. It propagated into a
design decision, and the design decision broke something.

**Status** fixed. P-521 serialized compressed at 67 bytes, and now serializes in
libp521's packed form at 66 bytes (docs/LIBP521.md). The test of the 67-byte
form went with it; `point_serializes_to_point_width` and `packed_points` check
the packed form.

---

## 7. P-384 and P-521 reduction is not constant-time audited

**Location** `secp/src/backend.rs`, the `reduce_from_p521` path (and, while it
existed, `reduce_from_p384`); and the libp521 hash reduction, `reduce` in
`musig2/src/ciphersuite.rs`, which reduces every libp521 hash, the nonce
hashes over the secret key among them.

The original `secp` crate hand-rolls a constant-time reduction circuit. This
fork defers to `elliptic-curve`'s `Reduce` and to `crypto-bigint`'s `rem`
instead, because porting the circuit was out of scope.

**What is known from the source.** The `p521` crate's own documentation states:

> The elliptic curve arithmetic contained in this crate has never been
> independently audited! ... it has not been thoroughly assessed to ensure that
> generated assembly is constant time on common CPU architectures.

`Scalar::reduce_from` (defect 9) and the libp521 reduction call
`crypto-bigint`'s `Uint::rem` (0.7 since the RustCrypto 0.14 upgrade). That is a shift-and-subtract loop whose
round count depends only on the modulus, each round choosing its result with a
branch-free select (`ct_select`), and the crate documents it as constant-time
in the dividend for a fixed modulus. So the source is constant-time by
construction; whether the compiler keeps it so is the open part.

**What was measured.** `musig2/src/ct_tests.rs` is a dudect-style test
(Reparaz, Balasch and Verbauwhede, DATE 2017): a fixed input against uniformly
random inputs, interleaved at random, timed with `rdtsc`, compared with Welch's
t-test at several crop percentiles. |t| > 4.5 is a leak. A control with a
deliberate early exit checks that the harness can see one. The tests are
ignored by default; the command is in the file's header.

Release build, pinned to one core of an Intel Xeon Platinum 8375C, rustc 1.100,
2026-12-18, `p521` 0.14.1 and `crypto-bigint` 0.7:

| Target | Samples | Median (cycles) | max \|t\| |
|---|---:|---:|---:|
| control: early-exit compare | 200,000 | 126 | **1332.0** |
| libp521 hash reduction (`reduce`) | 200,000 | 3,482 | 1.88 |
| `secp::Scalar::reduce_from` | 200,000 | 2,452 | 2.23 |
| `secp::MaybeScalar::reduce_from` | 200,000 | 714 | 1.82 |
| libp521 NonceGen (`SecNonce` build, incl. `dG`), secret key as class | 100,000 | 2,039,244 | 1.88 |
| `sign_solo`, secret key as class | 20,000 | 2,012,814 | 1.93 |
| `Scalar::base_point_mul` (`dG`), key 1 vs random | 100,000 | 3,358,324 | 1.49 |
| `Scalar::base_point_mul` (`dG`), dense fixed key vs random | 100,000 | 3,221,942 | 1.00 |

The same tests on `p521` 0.13.3 and `crypto-bigint` 0.5.5 also stayed below
2.2 at every target.

The control is caught at once; no P-521 target comes near the threshold,
including `dG` with the sparse key 1 that showed a difference on P-384 0.13 below.

The P-384 backend has since been removed, so the P-384 figures below cannot be
rerun from this tree. They are kept because the `p384` 0.13 finding was real,
and it was in the dependency, not in this fork.

P-384, same machine and setup, `--features p384,rand`; the P-384 suite's
hash to scalar is RFC 9380 `hash_to_field` over a 72-byte
`expand_message_xmd(SHA-384)` output. On `p384` 0.14.0, 2026-12-18:

| Target | Samples | Median (cycles) | max \|t\| |
|---|---:|---:|---:|
| control: early-exit compare | 200,000 | 100 | **881.0** |
| P-384 `hash_to_scalar` | 200,000 | 4,500 | 1.29 |
| `secp::Scalar::reduce_from` | 200,000 | 1,806 | 1.24 |
| `secp::MaybeScalar::reduce_from` | 200,000 | 384 | 3.65 |
| BIP-327 NonceGen (`SecNonce` build, incl. `dG`), key 1 vs random | 100,000 | 2,254,898 | 1.10 |
| `Scalar::base_point_mul` (`dG`), key 1 vs random | 100,000 | 2,153,362 | 1.90 |
| `Scalar::base_point_mul` (`dG`), dense fixed key vs random | 100,000 | 2,164,786 | 2.63 |
| `sign_solo`, key 1 vs random | 20,000 | 2,170,742 | 2.09 |

**A P-384 finding, gone in 0.14.** On `p384` 0.13.1, base-point
multiplication with the secret key 1 was slightly faster than with random
keys: |t| 6.55 and 7.77 in two 200,000-sample runs of the `dG` test, and 6.74
and 5.13 for NonceGen, which derives the public key. A standalone
reproduction against `p384` alone, 1,000,000 samples per class, gave |t| 8.26
for projective `G * k` and 10.55 with the affine conversion, and nothing
(at most 1.24) for a dense fixed key. The difference sat in the body of the
distribution, a few cycles out of 1.85 million. The same reproduction on
`p384` 0.14.0 stays below 2.2 for all four targets, and the in-crate tests
above find nothing. The multiplication is RustCrypto's `primeorder` code, not
this fork's.

**With precomputed generator tables.** `secp` now enables the curves'
`precomputed-tables` feature, so the constant-time `dG` used for keys,
nonces and signing reads a fixed-window table of multiples of `G`. Same
machine and setup, 2026-12-18:

| Target | P-521 median (cycles) | P-521 max \|t\| | P-384 median (cycles) | P-384 max \|t\| |
|---|---:|---:|---:|---:|
| control: early-exit compare | 128 | **1264.2** | 104 | **600.9** |
| hash to scalar (libp521 `reduce` / RFC 9380) | 3,502 | 1.91 | 8,704 | 1.34 |
| `secp::Scalar::reduce_from` | 3,888 | 1.09 | 1,708 | 2.08 |
| `secp::MaybeScalar::reduce_from` | 1,430 | 1.88 | 602 | 1.27 |
| NonceGen (`SecNonce` build, incl. `dG`) | 1,039,350 | 1.95 | 972,162 | 1.50 |
| `sign_solo` | 1,059,458 | 1.69 | 962,210 | 1.02 |
| `dG`, key 1 vs random | 1,001,930 | 0.74 | 940,238 | 1.24 |
| `dG`, dense fixed key vs random | 995,436 | 1.94 | 948,260 | 1.74 |

The table cuts P-521 `dG` from about 3.36 to 1.00 million cycles with no
timing difference found.

**Verification is now variable-time.** Partial and final signature
verification, the aggregated nonce and key aggregation use
`secp::vartime` (wNAF `mul_vartime` and `lincomb_vartime`). Every input
there is public: keys, nonces, coefficients, challenges and signatures. No
secret key or secret nonce passes through it; signing still uses the
constant-time operations measured above.

The exception is the signer's own check. `sign_partial` verifies the share it
has just produced before returning it, and the share is secret until then, so
that check runs on the constant-time arithmetic, not on `secp::vartime`.

**What this does and does not show.** No timing difference between the classes
was found on this CPU, compiler and sample size. That is evidence, not proof:
a smaller leak, another input class, another CPU or compiler, or a cache or
power side channel can escape a test like this. The machine code was not
inspected.

**Status** reductions measured on P-384 and P-521, no leak found on x86-64.
The key-dependent `dG` timing seen with `p384` 0.13.1 does not appear with
0.14.0. Closing the item fully needs an audit of the generated code. The P-521
tests remain in `musig2/src/ct_tests.rs`, ignored by default; the figures
above are from 2026-12-18 and have not been rerun since the other backends
were removed.

---

## 8. Testing is happy-path only

When this entry was written the fork tested correctness, not adversarial
behaviour: full sessions at several party counts, a wrong message and a wrong
key rejected, and constants pinned. Nonce reuse, rogue keys, invalid-curve
points, faults and fuzzing were all untested.

**What exists now.**

- **libp521's own vectors** (`tests/libp521_vectors.rs`): single-signer,
  adaptor, session, preprocessing and tweaked-key vectors, the packed point
  and 131-byte signature codecs over their whole header space, and a check
  that draft 4 and draft 5 signatures do not verify under each other.
- **Malformed and hostile input:** non-canonical point and signature headers,
  an infinite aggregate nonce, an adaptor point that cancels the final nonce,
  duplicate nonce pairs, a keyless adaptor pre-signature, every header byte of
  a serialized `KeyAggContext`.
- **Misuse of the signing API:** a secret nonce used with another key, a
  message other than the one bound at the first round, a first round without a
  secret key, `finalize` on an adaptor session, and the setup, contribution
  and incomplete-round errors of both rounds (`tests/api_coverage.rs`).
- **Bad shares:** partial verification, batch verification, the committee
  check and cross-session verification each reject a wrong share, a share
  moved between sessions and nonces from another session, and the fault search
  names every bad share (`tests/session_verification.rs`).
- **Nonce separation:** distinct messages, rosters and extra inputs give
  distinct nonces in every NonceGen mode.
- **Timing:** the dudect-style tests of entry 7.
- **The proofs:** the Lean development under `formal/lean/` is checked in CI.

**What still does not exist.**

- **nonce reuse as an attack.** The tests show nonces differ where they
  should; none extracts a key from a repeated nonce, and `SecNonce` can still
  be serialized and read back, so the type does not prevent reuse.
- **rogue-key attacks**, where a signer chooses a key to cancel another's
  coefficient. Key aggregation is tested for conformance, not against a chosen
  key.
- **invalid-curve and decompression attacks** beyond the canonical-encoding
  tests above.
- **fault analysis.** `sign_partial` verifies its own share before releasing
  it; no test injects a fault.
- **fuzzing** of the decode paths.

The absence is recorded rather than excused. A fork that has not been tested
against these says nothing about whether it is vulnerable, and publishing it
without saying so would misrepresent the risk.

---

## 9. `Scalar::reduce_from` panics on the wide curves

**Location** `secp/src/backend.rs` (then `secp/src/backend/p384.rs` and
`p521.rs`), `Scalar::reduce_from`

The documented contract, inherited from upstream, is `(z mod (n-1)) + 1`: a
non-zero scalar for every input. The secp256k1 path does that. The P-384 and
P-521 paths computed `(z mod n) + 1` and unwrapped it, which is zero whenever
`z mod n = n-1`, so the call panicked on that input class. `n-1` itself is one
such input on both curves, and on P-521 so is `2n-1`, since a 66-byte input
reaches past `2n`.

**How it was found.** In review, by reading the wide-curve branches against the
secp256k1 one, then confirmed by feeding `n-1` to the P-521 build.

**What it enables.** Nothing in the protocol: `musig2` calls
`MaybeScalar::reduce_from`, never `Scalar::reduce_from`. A direct caller of
`secp` that passes attacker-chosen bytes can be made to panic. A random input
hits the bad class with probability about `1/n`.

**Status** fixed. Both paths now compute `z mod (n-1)` with `crypto-bigint`'s
`rem` and add one. `reduce_from_matches_exact_vectors`, in `p521_tests` (and
in `p384_tests` while that backend existed), pins `MaybeScalar::reduce_from` and `Scalar::reduce_from` against
values computed independently: `0`, `1`, `n-2`, `n-1`, `n`, `n+1` and the
all-ones input on both curves, plus `2n+1` and `127n+3` on P-521, which check
that the 528-bit input is reduced fully.

---

## 10. `sufficient_for` ignored a fixed-output hasher's width

**Location** `musig2/src/hash.rs`, the default `Hasher::sufficient_for`

The check compared the requested width against the order and nothing else, so
`Sha256Hasher.sufficient_for(521, 66)` returned `true` although SHA-256 cannot
produce 66 bytes. The check meant to catch the PuTTY pairing at the type level
accepted it whenever the caller asked for enough bytes.

**What it enables.** Nothing at present. `hasher_for_order` never pairs a fixed
hash with an order wider than its output, and the fixed hashers assert on an
oversized request. The hazard was a caller trusting `sufficient_for` to vet a
hasher of its own choosing.

**Status** fixed. A fixed-output hasher is now sufficient only when `out_len` is
within its width. `sufficiency_table` asserts that SHA-256 and SHA-512 are
refused for a 521-bit order at 66 bytes.

**Today** `sufficient_for`, the hashers and the test are removed with
`hasher_for_order`.

---

## 11. A secret nonce was not bound to the signer's key

**Location** `musig2/src/nonces.rs`, `src/signing.rs`, `src/rounds.rs`

`SecNonce` held only `k1` and `k2`. `SecNonce::from_bytes` accepted BIP-327's
97-byte form but dropped the public key in it, the builder treated the key as
optional, and `sign_partial` signed with whatever secret key it was given.
`FirstRound` derived the nonce for the key at `signer_index`, but `finalize`
accepted any key in the set.

**What it enables.** This is the vulnerability BIP-327 1.0.0-rc.2 closed in
October 2022 (Seurin, Ruffing, Jin and Nick). A signer can be forged against,
including under its untweaked key, if it signs with tweaked individual keys
whose tweaks the attacker knows, its key appears more than once in a key set
with different tweaks, and it signs concurrently. The attacker picks the tweak
per session after seeing the nonces, using Wagner's algorithm.

**How it was found.** By running the official BIP-327 vectors: the fork signed
on `sign_error_test_cases` 7 and 10, a secnonce generated for another signer's
key and for the negation of the signer's own.

**Status** fixed, ported from upstream musig2 0.1.2 (`d2870d2f`). The secnonce
carries the signer's public key: 198 bytes on P-521, two 66-byte scalars and a
66-byte packed key. Building one requires the secret key
(`SecNonceBuilder::from_seckey`), `sign_partial` returns
`SigningError::SecNoncePubkeyMismatch` on a mismatch, and `FirstRound::new`
rejects spices whose secret key is not the signer's. The BIP-327 vectors that
found it are gone; `sign_for_aggregator_checks_the_message_and_the_key` covers
the mismatch.

---

## 12. Nonce generation encoded absent inputs differently from BIP-327

**Location** `musig2/src/nonces.rs`, `SecNonceBuilder::build`

With no secret key, the builder still hashed the seed, as `0 XOR H_aux(rand')`;
BIP-327 uses `rand'` directly. With no extra input, it left out the 4-byte
length; BIP-327 always writes it.

**What it enables.** Nothing. The nonce is still derived from fresh randomness.
It made nonces differ from other BIP-327 implementations, and official
`nonce_gen` case 3 fail.

**Status** fixed, ported from upstream musig2 0.1.2.

**Today** BIP-327's NonceGen is replaced by libp521's, checked against
libp521's session and preprocessing vectors.

---

## 13. A zero `secp256k1::Scalar` panicked on conversion

**Location** `secp/src/scalars.rs`, secp256k1 backend

`From<secp256k1::Scalar> for Scalar` unwrapped. Every `impl Into<Scalar>`
parameter in `musig2` accepts that type, so passing `secp256k1::Scalar::ZERO`
panicked.

**What it enables.** A panic on a chosen input.

**Status** fixed, ported from upstream secp 0.7.0 (`84a9c4c1`). `Scalar` takes it
by `TryFrom`; `MaybeScalar` maps zero to `Zero`.

**Today** the secp256k1 backends, and this conversion, are removed.

---

## 14. Zero tweaks were refused

**Location** `musig2/src/key_agg.rs`, the tweak methods

The tweak methods took a non-zero `Scalar`. BIP-327 allows `0 <= t < n`, and an
x-only zero tweak is not a no-op: it negates an aggregate key with odd Y.

**What it enables.** Nothing; a conformance gap.

**Status** fixed, ported from upstream musig2 0.4.1 (PR #16). The tweak methods
take `MaybeScalar`.

**Today** a zero plain tweak is still accepted and leaves the key unchanged.
The x-only case no longer exists: libp521 never negates a key.

---

## 15. An empty key set panicked

**Location** `musig2/src/key_agg.rs`, `KeyAggContext::new`

The constructor asserted that the key set was not empty.

**What it enables.** A panic on a caller's input.

**Status** fixed. It returns `KeyAggError`. Upstream still panics.

---

## 16. The adaptor point is not bound into the nonce coefficient

**Location** `musig2/src/signing.rs`, `sign_partial_adaptor`, and
`musig2/src/verification`, `verify_partial_adaptor`

The nonce coefficient is `b = H(R1 || R2 || Q || m)`; in libp521's terms,
`b = H("musig/binding", C(U), C(V), C(Q), m)`. The adaptor point `T` only
enters the challenge, through `R + T`. libsecp256k1-zkp adds `T` to `R1` before
computing `b`.

**What it enables.** If `T` can be chosen after the public nonces are exchanged,
an attacker can grind `T` across concurrent sessions, the way a Wagner-style
attack grinds the message
([scriptless-scripts#23](https://github.com/BlockstreamResearch/scriptless-scripts/issues/23)).
If `T` is fixed before the nonce exchange, nothing.

**Status** open. Upstream musig2 has the same construction at every version, and
it has not been reported there. Binding `T` into `b` would change every adaptor
signature this crate produces and make them match libsecp256k1-zkp's; that is a
protocol decision and is not made here. Until then, fix `T` before exchanging
nonces.

**Mitigation in the round API.** `FirstRound::new_adaptor` takes `T` when the
session starts, before the signer's public nonce exists, and `FirstRound`
keeps it: `finalize` and `sign_for_aggregator` take no adaptor point, and the
methods that did (`FirstRound::finalize_adaptor`,
`FirstRound::sign_for_aggregator_adaptor`) are gone. A caller of the round API
can no longer choose `T` late. The free functions `adaptor::sign_partial` and
`adaptor::verify_partial` still take `T` at signing time, so a caller using
them directly must still fix `T` before exchanging nonces. The coefficient
`b` is unchanged, so signatures are the same as before.

A session whose `T` cancels the final nonce is now rejected (entry 20), and
`SecondRound::finalize` refuses an adaptor session (entry 22). Neither binds
`T` into `b`; this entry stays open.

---

## 17. RFC 6979 signing panicked on the wide curves

**Location** `musig2/src/deterministic.rs`, `derive_nonce_rfc6979`

The `deterministic` module derives a single-signer nonce with RFC 6979 over
HMAC-SHA-256, in fixed 32-byte buffers, and copies the secret key into a
32-byte slot. On P-384 and P-521 the key is 48 or 66 bytes, so
`deterministic::sign_solo` and `deterministic::adaptor::sign_solo` panicked on
every call:

```
copy_from_slice: source slice length (48) does not match destination slice length (32)
```

The module's own tests were gated off the wide curves, so nothing ran it there.
Confirmed on both curves with a probe test.

**What it enables.** A panic, on every call, whatever the input. No signature
was ever produced, so no nonce was narrowed. Widening the copy alone would not
have been a fix: a 32-byte HMAC-SHA-256 output reduced mod a 384- or 521-bit
order is the PuTTY condition.

**Status** fixed by gating. The module exists only on the secp256k1 curve,
`not(any(feature = "p384", feature = "p521"))`, as the taproot tweak does. A
port to a wide curve fails to compile rather than panicking at run time. A
wide-curve RFC 6979 would need the curve's own hash and a `qlen`-wide
`bits2octets`, and is not attempted.

**Today** the module is removed with the secp256k1 backends. Single-signer
nonces follow libp521: a hash of the secret key, the public key, the message
and the caller's 32-byte seed.

---

## 18. `secp` formatting and encodings fixed at secp256k1 widths

**Location** `secp/src/points.rs`, `secp/src/scalars.rs`, `secp/src/serde.rs`

Defect 5 again, one crate down. Its fix derived the widths in `musig2`'s wire
types and left `secp`'s own encoding surface at secp256k1's: 32-byte scalars,
33- and 65-byte points, and their 64-, 66- and 130-character hex forms.

| Site | Was | Now |
|---|---|---|
| `Scalar` hex | 64-character buffer | `2 * SCALAR_BYTES` |
| `Point` hex, `Display`, `Debug` | 66- and 130-character buffers | `2 * COMPRESSED_POINT_BYTES`, `2 * UNCOMPRESSED_POINT_BYTES` |
| `Point::serialize_uncompressed` | `[u8; 65]` | `[u8; UNCOMPRESSED_POINT_BYTES]` |
| `Point::from_hex` | 65-byte buffer | `UNCOMPRESSED_POINT_BYTES` |
| zero scalar, infinity as hex | 64, 66 and 130 zeros | the backend's widths |
| zero and infinity detection in byte decoding | 32, 33 and 65 bytes | the backend's widths |
| array conversions | `[u8; 32]`, `[u8; 33]`, `[u8; 65]` | the backend's widths |
| serde | 32- and 65-byte buffers | the backend's widths |
| `k256::EncodedPoint::from(MaybePoint)` | dropped the tag byte | the uncompressed point, or the SEC1 identity |

A probe against the unfixed crates:

```
                                          P-384     P-521
format!("{:x}", scalar)                   panic     panic
format!("{:?}", point), point.to_string() panic     panic
point.serialize_uncompressed()            panic     panic
Point::from_hex(compressed hex)           ok        fails
MaybeScalar::Zero, written then read      fails     fails
MaybePoint::Infinity, written then read   fails     fails
AggNonce with an infinity, decoded        fails     fails
format!("{:?}", agg_nonce)                panic     panic
```

The `EncodedPoint` row is older than the fork. Upstream secp 0.7.0
builds the `EncodedPoint` from the uncompressed encoding with its tag byte cut
off, which no SEC1 parser accepts, so the conversion panicked on k256 as well,
for every point including infinity.

**Why nothing caught it.** `secp`'s own test modules use secp256k1 vectors and
are gated off the wide curves. `p384_tests` and `p521_tests` check `serialize`
widths but never format a point or a scalar. `tests/wire_roundtrip.rs`
round-trips `PubNonce` and `SecNonce` but not `AggNonce`, the one nonce type
that can hold infinity.

**What it enables.** Nothing an attacker can use. On P-384 and P-521,
printing a point, a public key for instance, with `{}` or `{:?}` panicked, as
did `{:?}` on anything holding one: nonces, and lifted and adaptor signatures.
Printing a scalar in hex panicked too. An `AggNonce` or `AdaptorSignature`
holding infinity could be encoded but not decoded. A dishonest signer can force
an aggregate nonce to infinity by choosing its nonce last. BIP-327 lets such a
session go on to partial signatures so the cheater is identified; here it
aborted at decoding instead. Any signer can abort a session by not answering,
so this gives a cheater nothing new. The zero and infinity hex strings were the
only silent outputs: wrong width, and refused on reading.

**Status** fixed. Two backend constants join `SCALAR_BYTES`:
`COMPRESSED_POINT_BYTES` and `UNCOMPRESSED_POINT_BYTES`, and every site above
takes its width from them. On secp256k1 every type and encoding is unchanged,
apart from the `EncodedPoint` conversion, which panicked before. On the wide
curves the array conversions now take the curve's widths; at secp256k1's
widths they never succeeded there. `secp/src/width_tests.rs` and the
`width_tests` modules in `musig2`'s `nonces` and `signature` run on all four
backends, without vectors. The `musig2` ones fail on P-384 and P-521 against
the unfixed `secp`.

**Today** the width tests run on P-521 alone. One row of the probe has changed
meaning: on P-521 infinity has no point encoding at all, because 66 zero bytes
are the finite point `x = 0`. Entries 19 and 25 follow from that.

---

## 19. Binding hash read before rejecting an infinite nonce column

**Location** `musig2/src/signing.rs`, `musig2/src/sig_agg.rs`,
`musig2/src/verification/context.rs`

Signing, aggregation and session verification computed the binding
coefficient `b` from the aggregate nonce `(R1, R2)` and only then rejected an
infinite `R1` or `R2`. On P-521 infinity serializes as 66 zero bytes, and those
bytes also encode a finite point: `x = 0` lies on the curve, and the packed
codec decodes it with even `y`. So `(∞, V)` and `((0, y), V)` hash to the same
`b`.

**How it was found.** Checking the implementation against the paper's
security experiment, which rejects either infinite component before reading
the binding oracle (Section 4.1, *Finish*).

**What it enables.** Nothing found. A session with an infinite column is
rejected before any partial signature is produced, so the shared `b` never
meets a secret. It is recorded because the implementation read an oracle the
proof says is not read, and because the encoding overlap is real.

**Status** fixed. `AggNonce::checked_session_nonce` rejects an infinite `R1`
or `R2` before hashing, and all three paths use it.
`infinite_column_is_rejected_before_the_binding_hash` shows the two nonces
share `b`, and that only the finite one is accepted. The overlap in the point
encoding is libp521's and is unchanged; `AggNonce` no longer serializes an
infinite column that way, but as a marker no point decoder accepts.

---

## 20. An adapted nonce at infinity reached the challenge hash

**Location** `musig2/src/bip340.rs`, `musig2/src/signing.rs`,
`musig2/src/sig_agg.rs`, `musig2/src/verification/context.rs`

An adaptor signature commits to the adapted nonce `R + T`. Nothing rejected
`R + T` at infinity, and infinity serializes as 66 zero bytes, the encoding of
the finite point `x = 0`. The challenge was then computed over those bytes and
no longer depended on `T`.

**What it enables.**

- **A forged pre-signature.** Pick any `s`, compute `e` over the zero bytes,
  and set `T = e*P - s*G` and `R = -T`. `adaptor::verify_single` accepted
  `(R, s)` under `T` for any public key `P`, with no secret key. No secret
  completes it: adapting gives a nonce at infinity. A party that treats a
  verified pre-signature as proof that the signer is committed was deceived.
- **A session that cannot finish.** With `T` equal to the negated final nonce,
  a MuSig2 session signed, verified and aggregated into an adaptor signature
  that no secret adapts. `T` has to be chosen after the nonces are known, the
  condition of entry 16.

**How it was found.** Asking what entry 19's encoding overlap does where a sum
of points, not a decoded point, is hashed.

**Status** fixed. All four paths reject an adapted nonce at infinity before
hashing: `SigningError::InfiniteAdaptedNonce` when signing,
`VerifyError::BadSignature` elsewhere, and `verify_batch` refuses a batch
holding such a row. `tests/adaptor_infinity.rs` builds both cases.

---

## 21. The message was dropped from the nonce outside the known-roster mode

**Location** `musig2/src/nonces.rs`, `SecNonceBuilder::build_libp521`

libp521's NonceGen hashes the message only when the roster is known. Called
without the roster, `SecNonce::generate(seed, seckey, Q, message, extra)` and
a builder with `with_message` ran the early mode, which has no message field,
and the message was silently left out. The documentation said it salted the
nonce.

**What it enables.** With a fresh random seed, nothing. If a seed repeats, by
a broken generator, a restored snapshot or a caller that relies on the message
for separation, one key signs two messages with one nonce, and two partial
signatures on one nonce give the secret key. The caller had asked for the
protection and did not get it.

**Status** fixed. When the mode has no slot for the message it is hashed into
the fresh randomness, under its own tag:
`fresh = D(32, "pqmusig2/nonce/salt/message", seed, C(Q), m, extra...)`. The
known-roster mode, which `FirstRound` uses, and the libp521 vectors are
unchanged. `message_changes_the_nonce_in_every_mode` checks every mode.

---

## 22. `SecondRound::finalize` returned an invalid signature on an adaptor session

**Location** `musig2/src/rounds.rs`

On a session started with `FirstRound::new_adaptor`, `SecondRound::finalize`
adapted the aggregate with a zero secret and returned `Ok` with a signature
that does not verify. Its documentation said it returned an error there.

**What it enables.** Nothing for an attacker. A caller who did not verify the
result would hold, and perhaps publish, an invalid signature.

**Status** fixed. It returns
`RoundFinalizeError::InvalidAggregatedSignature`; `finalize_adaptor` is the
call for an adaptor session. The `adaptor_rounds` tests check it on every
adaptor session they run.

---

## 23. Nonce builder constructors panicked without a secret key

**Location** `musig2/src/nonces.rs`

libp521 derives a nonce from the secret key, so a builder needs one.
`SecNonceBuilder::from_pubkey` and `SecNonce::build_with_pubkey` built without
it, and `build` then panicked unless a key had been added through spices in
between.

**What it enables.** A panic on a caller's input, on a path the API offered.

**Status** fixed by removal. Both constructors are gone, the builder's secret
key is not optional, and `build` cannot panic. `FirstRound::new` still returns
`RoundSetupError::MissingSecretKey` without one.

---

## 24. `reveal_secret` returned a value for an unrelated adaptor signature

**Location** `musig2/src/signature.rs`, `AdaptorSignature::reveal_secret`

BIP-340 negates a nonce with odd Y, so recovering the adaptor secret `t` from
a pre-signature and its completion has two cases: `t*G = R - R'`, returning `t`, and
`t*G = R + R'`, returning `-t`. libp521 never negates a nonce, but the second
case was still there. It matched
only a pre-signature that does not belong to the final signature, and the
value it returned did not adapt it.

**What it enables.** Nothing found. A caller could be handed a "secret" for a
pair of signatures that are not related.

**Status** fixed. Only `R' + t*G = R` returns a value.
`reveal_secret_has_no_negated_nonce_case` checks both.

---

## 25. Decoders accepted or produced a different object

**Location** `musig2/src/key_agg.rs`, `KeyAggContext::from_bytes`;
`musig2/src/nonces.rs`, the `AggNonce` encoding

Two cases of bytes that did not mean what the sender held.

**The `KeyAggContext` parity bit.** The header byte kept BIP-327's x-only
parity bit. `to_bytes` never sets it, but `from_bytes` honoured it and negated
the aggregate key: one flipped bit in a valid context decoded to a context for
`-Q`, a key the roster does not give.

**`AggNonce` at infinity.** An infinite column was written as 66 zero bytes,
which read back as the finite point `x = 0`. An aggregator whose sum was
infinite sent bytes that every signer read as a different, finite nonce.

**What it enables.** Nothing found. Signatures under `-Q` do not verify under
`Q`, and a session with an infinite column is rejected by whoever holds the
real nonce. Both are recorded because a decoder that returns something other
than what was encoded is where the next defect starts; entry 20 is an example.

**Status** fixed. `from_bytes` rejects a header byte with any bit set other
than the tweak bit, and the round-trip test tries all 256. `AggNonce` writes an
infinite column as the header byte `0x7E` and 65 zero bytes, which no point
decoder accepts and only `AggNonce::from_bytes` reads back, as infinity. That
marker is this crate's, not libp521's, which has no encoding for infinity.

---

## Test vectors

The crate is checked against libp521's own vectors, in
`tests/libp521_vectors.rs`: single-signer and adaptor signatures, a full
session, preprocessing, a tweaked key, and the 131-byte packed signature
against independently computed values. Draft 4 is the default; the draft 5
tests run under `p521-short-challenge`.

There are no other external vectors. While the fork had a secp256k1 backend it
ran the official BIP-327 and BIP-340 vectors, which is how defects 11 and 12
were found, and it carried its own P-384 vectors from a separate Python
implementation. All of those were removed with their backends. What they
showed about the shared code, the round state machine, the encodings and the
key aggregation structure, is no longer re-checked by them; the libp521
vectors and the tests listed under entry 8 are what cover that code now.

One lesson from that period still applies. Until 2026-12-09 the BIP-327
directory held a reduced set of cases, and the in-crate tests skipped error
cases by index, so a passing suite showed neither defect 11 nor 12. A vector
file proves only the cases it contains.

## What was found and fixed during development

Recorded because the pattern matters more than the incidents.

**A transcribed constant was wrong.** The P-521 group order was written into
`secp` off by one byte throughout, because a leading `01` was read as padding.
Caught by a test that pins the constant against its hex. Now
`p521_tests::the_order_constant_matches_its_hex`.

**A library flag was read as a mathematical fact.** This fork claimed P-521
"has no point compression" in eight places, on the strength of the `p521`
crate's `PointCompression = false`. That flag controls which form
`EncodedPoint` emits. The curve's field prime is 2^521 - 1, which is 3 mod 4,
so SEC1 compression works — a 67-byte encoding against 133. Verified by
round-tripping the generator through a hand-built compressed encoding. Now
`p521_tests::p521_supports_point_compression`.

**A crate was declared not to exist.** Three documents stated that no RustCrypto
crate exposes secp521r1 with the `elliptic-curve` trait surface. The `p521`
crate has existed since 2018. The real obstacle was version skew, which is a
different and much smaller problem.

The lesson common to all three: an assertion was written down, repeated across
documents, and treated as established. Each was wrong, and each was wrong in
the same way — a claim survived because nothing checked it against a source.

---

## Recommendations before anyone builds on this

1. **Do not put value at risk on this code.** It implements a draft
   specification, on curve arithmetic its own authors describe as unaudited
   (entry 7), and it has had no external review. The earlier advice to use the
   secp256k1 path for anything real no longer applies: that path is gone.

2. **Fix the adaptor point before exchanging nonces** (entry 16). The round
   API does this for you. The free functions do not.

3. **Use a fresh random nonce seed for every session.** Entry 21 is closed,
   but no fix makes a repeated seed safe in general, and a `SecNonce` can be
   serialized and read back.

4. **Treat entry 8 as the gating item.** Rogue-key, invalid-curve, fault and
   fuzz testing do not exist yet.

5. **Do not publish a version number.** This is a working fork with a known
   open defect (16) and open assurance items (7, 8). A release implies a
   stability claim the code does not support.

---

## What the fixes changed

Defects 1 to 18 were fixed while the fork had four backends. Their effect on
output is history now: the move to libp521 changed every key, nonce and
signature on P-521 again, and no build of this repository verifies signatures
from a build before it. The record of which fix changed what on which curve is
in the git history of this file.

Since the move to libp521:

- **Defect 19** changes no output. It changes the order of two checks.
- **Defect 20** changes no valid signature. Pre-signatures and sessions whose
  adapted nonce is at infinity are now refused.
- **Defect 21** changes nonces from `SecNonce::generate`, and from a builder
  given a message without the roster. `FirstRound` nonces and the libp521
  vectors are unchanged. A nonce is used once, so nothing stored depends on
  the old values.
- **Defect 22** turns a wrong `Ok` into an error.
- **Defect 23** removes `SecNonceBuilder::from_pubkey` and
  `SecNonce::build_with_pubkey`. Callers move to the `from_seckey` forms.
- **Defect 24** turns a wrong `Some` into `None`.
- **Defect 25** changes one encoding: an `AggNonce` with a column at infinity.
  Every finite nonce and every `KeyAggContext` this crate wrote still reads
  back the same.

## The pattern, restated

Defects 1 through 6 are all the same mistake: a width or a hash stated as a
literal where it should have been derived. Defect 18 is the same mistake in the
crate beneath: the fix for defect 5 stopped at the crate boundary.

That is not a coincidence. The original crate was written for one curve, so
every constant was correct, and correctness by accident is indistinguishable
from correctness by construction until the curve changes. The fix in each case
is the same — derive it — and the tests added here assert the derived value
rather than the literal.

Two of the six were found by writing tests, and two more by correcting a false
belief. Reading the code found the other two. A record built only from reading
would have missed half of them.

Defects 19, 20, 22, 24 and 25 are the same mistake pointed the other way. The
code was ported from BIP-340 and BIP-327 to libp521, and behaviour that was
right there survived where libp521 has no counterpart: an encoding for
infinity, a negated nonce, an x-only parity bit, a signature finalised without
an adaptor. Each was correct by inheritance and wrong by specification. The
check that finds them is the same each time: for every branch, ask which
sentence of the libp521 specification it implements.
