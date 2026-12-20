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

## Finite probability reduction

The generic theorem in Main.lean accepts an advantage inequality.
The specialized endpoint `Audit.Finite.Games.corollary` derives it from
finite counting and the explicit obligations in `Games.Evidence`.
It still takes the adjusted AOMDL assumption. This is a conditional
result. An instance for every typed AGM adversary remains open.

For a nonempty list of M equally weighted worlds, repetitions represent
multiplicity. With S = n · 2^528, the advantage unit is 1/(2MS).
An event with h hits has score 2hS, half has score MS, and the loss
deducted is 2M times the integer SΔ. Natural subtraction saturates at
zero. This also handles odd M without rounding half. The group order
is a parameter satisfying n > 0 and 2^528 ≤ 129n.

* Probability.lean checks a partition separately for each test. Every
  block permutes the full raw draw range. Each hit must give a single
  target residue in its block. Distinct quotients bound its number of
  preimages. The proof adds the five terms of Theorem 1 without assuming
  independence between failure events. Frozen.valid constructs the
  single-target condition from fixed history and injectivity on residues.
* Reduction.lean constructs the identity tests from the actual tape
  coordinates, proves their coverage, removes the identity branch on
  clean paths and connects the two scan certificates to the returned
  logarithms. Games.reduction then applies the counting theorem.
* Coverage.lean is independent of that endpoint. It proves the temporal
  implication of Lemma 4 under atomicity and clean rejection guards,
  lookup agreement given a common qualifying record and uniqueness,
  and the final affine expansion and contradiction of Lemma 6.
  These abstract facts have yet to be instantiated on the simulator.

### Remaining protocol obligations

| Paper | Still required for an end-to-end theorem |
| --- | --- |
| Lemma 1 | Construct the joint law with the correct real and simulated marginals and prove equality of answers and win flags off identity. |
| Lemmas 2–3 | Build the digest, roster and binding tests from actual first assignments, justify the partitions and derive the catalogue size bounds. |
| Lemma 4 | Derive the time and rejection premises from the completed trace, including nested calls. |
| Lemma 5 | Derive the frozen history and qualifying records at each adaptive draw and instantiate the challenge tests without conditioning on future delivery. |
| Lemma 6 | Prove that every clean win yields both scan heights and the correct solution vector over the field. |

In particular, the finite world list and the real state function are
inputs. The type of a catalogue alone does not establish that its events
cover protocol failures. The clean-win scan obligation is where missing
coverage must be ruled out. Neither arbitrary tape functions nor a Rust
byte interface are certified as ideal oracles.
