# Provenance

MuSig2-P521 derives from these public-domain crates:

| Component | Source | Version | License |
|---|---|---|---|
| `musig2` | [conduition/musig2](https://github.com/conduition/musig2) | 0.1.1 | Unlicense |
| `secp` | [conduition/secp](https://github.com/conduition/secp) | 0.3.0 | Unlicense |

`secp/src/vartime/trees.rs` ports methods, not code, from note 000002 of
[anthropics/crypto-notes](https://github.com/anthropics/crypto-notes) (MIT or CC0 1.0): addition over a common
denominator and its symmetric form (chapter 3), and per-key tables for repeated verification (chapter 8). The
doubling and mixed addition are the standard dbl-2001-b and madd-2007-bl of the Explicit-Formulas Database.
`secp/src/comb.rs` ports, in the same way, the signed comb (chapter 5, after Hamburg's signed multi-comb) and the
shortened scalar that keeps it free of exceptional cases (chapter 6).

Upstream authorship and licenses are retained. Both crates are maintained
locally because the fork changes their internals.

## Current structure

`musig2` keeps the upstream protocol modules: `key_agg`, `nonces`, `rounds`,
`signing`, `sig_agg`, and `signature`. Verification is grouped in
`verification/`. P-521 protocol hashes and point conventions live in
`ciphersuite.rs`; the optional Draft 5 feature changes the profile.

`secp` keeps the upstream point/scalar wrappers and arithmetic traits.
`backend.rs` supplies P-521 constants and packed encoding, backed by
RustCrypto `p521`. `vartime/` provides arithmetic for public verification
inputs. The CLI uses the same library types.

## Differences from upstream

- P-521 is the only backend; secp256k1 and P-384 support were removed.
- Scalars and packed points occupy 66 bytes. Signatures occupy 132 bytes.
- Protocol hashes and nonce generation follow libp521 Draft 4 by default;
  `p521-short-challenge` selects Draft 5.
- The fork includes `Keypair`, session verification contexts, batch and
  cross-session verification, and libp521 interoperability vectors.
- The former multi-curve analysis crate, unused hash-selection abstraction,
  and other-curve fixtures are removed. Earlier measurements remain in Git
  history and explicitly historical documents.

Crate names and upstream base versions remain `musig2` 0.1.1 and `secp`
0.3.0. Both set `publish = false`. These versions do not imply compatibility
with upstream's wire format. The workspace commits `Cargo.lock` for
reproducible builds.

## Why `analysis/` was removed

The separate `pqmusig2-analysis` crate held early multi-curve width and hash
experiments. Neither protocol crate depended on it, and the performance
harnesses live in `musig2/benches/` and `secp/benches/`. It is not required
to build, test, or benchmark the P-521 implementation.

The workspace therefore contains only `musig2` and `secp`. Recorded
secp256k1 MuSig2 comparisons remain in the [README](../README.md), with
earlier measurements in [PERFORMANCE.md](PERFORMANCE.md). The removed
experimental code remains available in Git history.
