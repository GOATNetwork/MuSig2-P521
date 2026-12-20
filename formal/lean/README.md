# Lean verification of the typed simulator

This directory accompanies [A 256-Bit Challenge for Two-Round Schnorr
Multisignatures on P-521](../../docs/paper/MuSig2-P521.pdf). It covers the
resource bound in Lemma 7, a state correspondence at typed instruction
boundaries, and the conditional work transfer in Corollary 1.

## Reproduce

Use Lean 4.19.0 with its standard library. From this directory run

```sh
bash check.sh
```

The script compiles each module in dependency order and treats warnings as
errors. No network access, Mathlib, Python or SMT solver is needed once Lean
is installed. `Program.txt` contains the accounting listings. Lean reads
them directly and checks the embedded copy, line prices and phase allowances.
The executable checks in `Regression.lean` are separate from the proof terms.
The main results depend on Lean's standard axioms only.

## What to inspect

| File | Role |
| --- | --- |
| [Main.lean](Main.lean) | `Audit.Exact.lemma7` and `Audit.Exact.corollary1` |
| [Trace.lean](Trace.lean) | `everyPrefix` and `observables` cover the PC, counters, live slots, heap, replies, exit reason, result and completion query count |
| [Protocol.lean](Protocol.lean), [Chronology.lean](Chronology.lean) | Reference interpreter on typed oracle tapes and ordered requests |
| [WordStore.lean](WordStore.lean), [Tables.lean](Tables.lean) | Lossless radix representation, cache reads and writes, nested challenges and first assignments |
| [Handlers.lean](Handlers.lean), [Control.lean](Control.lean) | Seven request ports, fetch, handler and write-back phases, correspondence by induction |
| [Eliminate.lean](Eliminate.lean), [Output.lean](Output.lean) | Pivoting, unit-row completion, both elimination passes and decoded replies |
| [Billing.lean](Billing.lean), [Simulation.lean](Simulation.lean) | Static upper charges independent of a fabricated execution trace |
| [Transfer.lean](Transfer.lean), [Instantiation.lean](Instantiation.lean) | Worst-case costs, the empty class, bit thresholds and common sample space |

The machine executes requests on encoded banks and registers. The proof
compares states after any finite prefix, so it also applies along a path
chosen adaptively. Charges may reserve work for a more expensive branch.
These allowances do not generate machine transitions or extra oracle calls.
The output transfer charge uses the number of words actually returned.

## Exact scope

This is a typed, functional register machine. A request handler is a
structured operation. Keys index logical banks. Fixed-width limbs represent
natural numbers losslessly, with a one-limb theorem for positive values
that fit. The model does not establish physical memory layout, absence of
overflow in a particular compiler, or instruction-by-instruction
correctness of a compiled binary. The source tariff, trie accounting and
rectangular elimination charges are abstract conventions. They do not
measure execution time of Lean or Rust.

Corollary 1 takes the advantage inequality of Theorem 1 and the adjusted
AOMDL premise as explicit hypotheses. The intended ordered success scale
uses one-half and subtraction of the paper's loss. The oracle functions,
probability functional, and real-game event are parameters. The proof
does not certify the probability reduction in Lemmas 1–6, concrete nonce
generation, raw byte queries or randomized batch acceptance.
