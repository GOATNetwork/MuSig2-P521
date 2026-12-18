# Verification benchmarks: libp521 Draft 4 and Draft 5

Every partial-signature verification path at 10, 32, 100 and 256 signers, under
libp521 Draft 4 (`--features p521`) and Draft 5 (`--features p521-short-challenge`,
the 256-bit challenge).

- Commit: d86c258 plus `musig2/benches/matrix.rs`.
- Machine: Intel Xeon Platinum 8375C @ 2.90 GHz, 16 vCPUs (AWS), one thread.
- Toolchain: rustc 1.100.0, `p521` 0.14.1, `primeorder` 0.14.0, release profile (`opt-level = 2`).
- Method: median wall time of 3 to 200 runs per cell (about one second each), and the peak heap growth of one run, counted by a wrapping allocator. Session contexts are built inside the timed operation. Draft 4 and Draft 5 ran one after the other on the same machine.
- Reproduce: `cargo bench --no-default-features --features p521,rand --bench matrix`, then the same with `p521-short-challenge`.

Operations:
- `single`: `verify_single` of the aggregated signature.
- `individual`: `verify_partial` per share.
- `shared`: one `SessionVerificationContext`, then `verify` per share.
- `batch`: `verify_batch` (factored from 8 shares).
- `committee`: `verify_complete_committee`.
- `per_session_x10`: 10 sessions, batched one at a time.
- `cross_session_x10`: the same 10 sessions in one `verify_batch_across_sessions` call.
- `fault_bisect`: `verify_batch` with one tampered share.

## Time, ms

| operation | 10 v4 | 10 v5 | 32 v4 | 32 v5 | 100 v4 | 100 v5 | 256 v4 | 256 v5 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `single` | 1.35 | 0.51 | 1.42 | 0.90 | 1.40 | 0.90 | 1.42 | 0.91 |
| `individual` | 25.90 | 26.16 | 86.08 | 85.12 | 272.90 | 261.66 | 692.45 | 668.76 |
| `shared` | 16.37 | 16.10 | 52.41 | 48.88 | 161.48 | 153.13 | 407.93 | 386.07 |
| `batch` | 6.76 | 6.95 | 14.18 | 14.11 | 36.06 | 35.62 | 84.73 | 84.82 |
| `committee` | 6.89 | 7.12 | 14.59 | 14.57 | 32.63 | 37.66 | 89.62 | 88.28 |
| `per_session_x10` | 67.00 | 67.81 | 140.87 | 141.20 | 344.14 | 359.82 | 807.45 | 828.25 |
| `cross_session_x10` | 43.82 | 44.54 | 105.75 | 104.74 | 233.56 | 245.15 | 513.75 | 522.13 |
| `fault_bisect` | 22.75 | 21.71 | 48.29 | 47.56 | 107.43 | 108.29 | 243.90 | 245.49 |

Column headers are signers and draft (v4, v5).

## Peak heap, KiB

Draft 5; Draft 4 is the same within 1 KiB.

| operation | 10 | 32 | 100 | 256 |
|---|---:|---:|---:|---:|
| `single` | 0.3 | 0.3 | 0.3 | 0.3 |
| `individual` | 0.4 | 0.4 | 0.4 | 0.4 |
| `shared` | 0.4 | 0.4 | 0.4 | 0.4 |
| `batch` | 33.5 | 102.8 | 327.7 | 822.0 |
| `committee` | 33.5 | 102.8 | 327.7 | 822.0 |
| `per_session_x10` | 33.5 | 102.8 | 327.7 | 822.0 |
| `cross_session_x10` | 580.5 | 551.7 | 1546.3 | 3766.9 |
| `fault_bisect` | 42.3 | 102.8 | 327.7 | 822.0 |

## Factored against merged, one session

From the ignored `factored_vs_merged_timing` test (`--release`). Each cell is a mean over a few runs, taken in a single pass, so it is noisier than the tables above. `verify_batch` uses the factored form from 8 shares.

| signers | v4 factored | v4 merged | v4 ratio | v5 factored | v5 merged | v5 ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 3.11 | 1.75 | 1.78 | 3.23 | 1.86 | 1.74 |
| 5 | 3.86 | 3.37 | 1.15 | 4.01 | 3.29 | 1.22 |
| 10 | 5.17 | 5.74 | 0.90 | 6.00 | 5.87 | 1.02 |
| 20 | 8.38 | 9.92 | 0.85 | 9.24 | 10.83 | 0.85 |
| 32 | 11.99 | 14.47 | 0.83 | 12.89 | 16.54 | 0.78 |
| 50 | 17.00 | 24.50 | 0.69 | 18.40 | 24.60 | 0.75 |
| 100 | 23.04 | 31.28 | 0.74 | 34.17 | 49.52 | 0.69 |
| 128 | 43.89 | 62.52 | 0.70 | 42.09 | 62.69 | 0.67 |
| 170 | 57.36 | 86.14 | 0.67 | 56.95 | 83.14 | 0.69 |
| 171 | 59.38 | 79.02 | 0.75 | 55.95 | 59.50 | 0.94 |
| 200 | 66.72 | 90.38 | 0.74 | 58.36 | 88.09 | 0.66 |
| 256 | 83.10 | 111.35 | 0.75 | 84.97 | 110.75 | 0.77 |
| 511 | 158.13 | 195.49 | 0.81 | 168.51 | 195.79 | 0.86 |
| 512 | 138.97 | 186.00 | 0.75 | 138.37 | 197.99 | 0.70 |
| 1024 | 240.03 | 350.09 | 0.69 | 150.66 | 214.26 | 0.70 |

## Reading

- **Draft 5 changes one path: single Schnorr verification.** It takes 1.35–1.42 ms under Draft 4 and 0.51–0.91 ms under Draft 5, 36–62% less. There `e·Q` is its own wNAF, which skips the short challenge's leading zero digits.
- **Every partial-signature path is unchanged within noise**, about ±5% with one outlier at +15%: individual, shared, batch, committee, per-session, cross-session and bisection.
  - In an individual check, `e·A_i` shares its doublings with the full-width `b·R2`.
  - In the factored batch, `e` multiplies one point per session.
  - In the cross-session batch, each signer's merged coefficient `Σ ρ_ij e_j` is about 512 bits under either draft.
- **The verifier-side gains do not depend on the draft.**
  - At 100 signers, `batch` (36 ms) is 7.6× faster than `individual` (273 ms) and 4.5× faster than `shared` (161 ms).
  - At 256 signers it is 8.2× and 4.8× faster.
  - Ten sessions in one cross-session batch take 0.64–0.75× the time of ten separate batches.
- **Factored beats merged from about 20 signers** under both drafts, with ratios of 0.66–0.94. There is no crossover at the Pippenger threshold (171 or 512 signers). Below 10 signers merged is faster, which is why `verify_batch` switches at 8.
- **Memory is small.** One 256-signer batch peaks at 0.8 MiB, and ten 256-signer sessions in one cross-session batch at 3.7 MiB.
- **Noise.** The same cell differs by up to about 15% between runs on this machine, and the single-pass sweep by more. For example, 100 signers factored took 23 ms in the Draft 4 sweep, 34 ms in the Draft 5 sweep and 36 ms in the matrix. Differences smaller than that are not findings.
