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

CI runs the same script on every change under this directory
([lean.yml](../../.github/workflows/lean.yml)). It also fails if a module is
missing from `check.sh`, or if a file contains `sorry` or declares an axiom.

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
result. Instance.lean and Domain.lean discharge the obligations for a
group and an adversary policy with bounded requests, as described under
"The instantiated endpoint" below.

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
  The instantiated endpoint does not go through these abstract facts.

### Coupled execution and trace bounds

The more specialized endpoint `Audit.Finite.Source.reduction` constructs
`Games.Evidence` from a finite source law and `Source.Remaining`.

* Joint.lean forms the Cartesian product of a fallback world drawn
  uniformly from the nonidentity sublist and an unconditional world.
  On identity the real side uses the entire fallback world. Otherwise
  both sides use the unconditional world. Counting proves both marginals
  for arbitrary events, retaining repeated worlds with their multiplicity.
* Views.lean drives an adaptive policy on the public key and reverse
  answer history. The real signer uses secret scalars. The simulator
  uses the logarithm of a group expression. The opening and homomorphism
  laws imply equality of shares. Both sides share the typed dispatcher,
  including private cache operations. The proof covers this instrumented
  real game only. It does not compare a separately coded lazy oracle.
* Coupled.lean lifts the base coordinate partitions to the joint support
  and proves equality of the final driver states on nonidentity worlds.
  The seed must be good to witness nonempty conditional support.
* ProductLaw.lean proves that filtering a Cartesian power for nonidentity
  points gives the Cartesian power of the nonzero alphabet. The separate
  realProduct theorem requires an input permutation and a factorization
  through the coins and encoded points. Coordinate uniformity alone
  does not imply joint independence. Source.reduction does not require
  or establish that stronger law.
* Digest.lean replays actual requests. On a fresh eligible roster it
  records comparisons against earlier eligible digests and earlier
  external weight digest fields. The monitor ignores requests after
  output. Its length is bounded by the triangular term plus the
  cross term using actual counters, including hits in the upper bound.
* BindingLog.lean replays the actual request tags. A live finish can
  register its list before drawing a binding. A binding miss compares
  against old residues, roster ratios and ratios from prior challenge
  rows. The monitor uses the first matching roster in newest-first
  order. A challenge cache hit retains its old row. A fresh nested
  challenge enters the book only after freezing the targets.
  Binding.snapshot proves the resulting log equation. Binding.detected
  proves that each matching target at any fresh binding persists in the
  final log. Source.bindingClean excludes all three target families on
  clean catalogue paths. The length proof gives B(B + Ds + Cs) using
  replay counters. Both digest and binding logs append chronologically.
* ChallengeLog.lean computes the three challenge tests from the replay.
  The pending residue participates in the slope tests. Only earlier
  completed bindings enter the final lookup, which requires one matching
  record per required slot and excludes the current address. The monitor
  records a new binding even when the nested challenge hits the cache.
  Challenge.scheduleFixed proves local invariance under replacement of
  the challenge function at fixed prior state, history and request.
  Challenge.fixedDraw counts at most s + sB + 1 matching words out of
  2^256 when B bounds installed residues. Challenge.fits bounds all
  recorded comparisons by C(s + sB + 1). Source.challengeClean excludes
  all three recorded target families on a clean execution.
* RosterLog.lean registers eligible list misses. Its checks cover point
  targets, the two disjoint slot cases, prior binding slopes and the
  final lookup using the prior history. The point target uses the
  mathematical logarithm on the proof tape. This observer is outside
  the timed solver. The second position has fixed weight one and cannot
  be the random pivot. RosterLog.pivotFixed proves target invariance
  under changing that raw column when slopes are unchanged.
  RosterLog.productsFixed proves lookup invariance under such changes.
  The count is at most D(D+B+C+s+sB+1). Source.rosterClean rules out
  recorded matches on clean paths.
* Slots.lean maps replay counts to the four test capacities and proves
  their monotonicity up to the budget. TraceReduction.lean turns indexed
  comparisons into a catalogue and applies the finite reduction.

### Adaptive sampling

Adaptive.lean enumerates independent function tables on a finite list
of typed addresses. The policy sees the entire chronological read
history, stored newest first. Repeats read the same value. For each
specific history H and fresh next address q in the domain, conditional
proves the exact count identity

    count(H and table[q] = v) * alphabet(q) = count(H)

for every in-range v. It holds even for unreachable histories and gives
conditional uniformity whenever H has positive mass. The proof changes
one table cell in both directions and partitions the product into full
fibers of that cell. Independent coins can be fixed before the policy runs.

AdaptiveLayout.lean allows the selected address to vary across fibers.
A Rule fixes the selected address and target when only that address
is resampled. fromPolicy derives this stability from a fresh read after
an adaptive history. Product.layout groups by selected address, lifts
fibers through independent coins and constructs the Layout partition.

### From replay to the four layouts

Source.productReduction takes a product model, distinct public keys on
live fresh roster registrations and scan inputs for clean wins. It computes the four
selectors from the recorded addresses and targets. The caller no longer
provides an Index for each ordinal.

* Provenance.allRows checks that every recorded raw word is the value of
  its typed tape address, has the corresponding alphabet and never refers
  to a reserve cell. For the roster this uses the nonunit pivot position.
* RosterLog.screened charges a reused digest or prior external weight
  field to the digest log before any roster comparisons. The roster
  monitor skips these comparisons. Digest fields are reduced to 512 bits
  in the monitor for auxiliary tables outside the sampled domain. This
  leaves typed 512-bit fields unchanged.
* Selection.Model.rule selects the address of the actual comparison.
  Absent ordinals use an independent reserve cell of the correct width.
  This construction requires the product support to contain the reserve
  cells. They have no protocol port and changing them cannot change an
  execution. They are used only to partition inactive worlds.
* Transaction.lean compares the logs through the relevant request.
  BatchSync.lean preserves each target charged to the changed address.
  Comparisons charged to other columns may change their targets, while
  their positions through that request must remain aligned. WeightCut
  proves the single-column update for distinct keys. LocalCuts checks
  the relevant dispatcher branches. PolicyPrefix derives the shared
  adaptive request from equality of earlier local transitions.
* ReplayCuts.lean derives the selector stability needed by Product.layout.
  Selection.Model.conditionalOfDistinct proves the following exact identity for
  any of the four actual replay logs, with fixed other coins and a
  specified address q, comparison ordinal i and target r. Let E denote
  the event that row i charges q with target r. For every in-range v,

      count(E and table[q] = v) * alphabet(q) = count(E).

  The theorem counts active
  comparisons, including the zero-mass case. It does not condition on
  winning or on the subsequent delivered set.

### Why the adaptive prefix is preserved

LastCharge locates the last request charging a selected address.
FreshCharge proves that this request uses a fresh draw. FirstRead works
backwards through the preceding requests. Absence after a live step
implies absence before it, equality of the two driver states after that
step and equality of the updated monitor books. Stopped steps are inert.

DigestLocal, BindingLocal, ChallengeLocal and WeightLocal prove these
implications for the actual dispatcher and monitors. The weight case
tracks both previous digest fields and external weight queries. The
challenge case includes nested reads during binding. ChronologyProof
combines them into Selection.Model.chronology. The adaptive policy can
change its later requests after seeing the current answer.

### From scan inputs to output words

SharePorts.lean checks the dispatcher writes. ShareTrace.lean follows
live session numbers through starts, consumption, duplicate finishes
and stopped requests. For each delivered row i it recovers the session
number k_i from the actual path. Budget acceptance bounds 2*k_i by d.
These even columns form an identity block on the delivered rows, even
when sessions finish out of order.

RowResidual.lean eliminates these columns from the terminal row T. For
each coefficient column c the remaining value modulo n is

    R(c) = T(c) - sum_i T(2*k_i) * F(i,c).

If R(c) is nonzero, this linear form separates T from all delivered
rows. For delivered row i, compare its pivot coordinate times R(c) with
the same residual form times T(2*k_i). Equality holds on every other
row and fails on row i. ScanFirst.lean transports these separating tests
through swaps and elimination on the remaining rows. An unpivoted row
at the end would be zero on all coefficient columns, contradicting its
test. Rows.firstHeight therefore needs no scan result as input.

FinalCheck.lean uses the actual Challenge.before and Challenge.detected.
When all nonce residuals vanish, coverage must identify a live fresh
request with successful roster lookup and coefficient computation.
Its computed slope must be nonzero and its affine evaluation must equal
R(1). If R(1) also vanished, the final target would equal the recorded
challenge and contradict the clean log. Games.span and Games.order give
the bound on the 256-bit challenge used for this equality.

ScanRows.lean defines the original augmented equations by a modular dot
product on columns 1 through d. It proves preservation under scaling
and subtraction, bounds every skipped column and checks the exact rows
appended by complete. The first height and the sweep length imply that
these rows fill the square system.

Rows.secondFull in ScanPivot.lean derives the second height from the
first height, canonical input coefficients and the inverse law for
nonzero field elements with modulus greater than one. It uses neither
the augmented right-hand side nor the correctness of any log value.

1. ScanRelation.lean proves that each pivot preserves in both directions
   every relation expressing column k+1 as a linear combination of the
   first k columns. An auxiliary tape encodes the coefficients of that
   relation. Its modulus is the only field shared with the original tape.
2. ScanGap.lean proves that such a relation on the original rows forces
   the first scan to skip column k+1. All remaining candidate rows are
   zero in the first k positions. The relation therefore forces a zero
   in the next position as well. The actual completion writes a unit row
   for that skip, contradicting the relation on the completed matrix.
3. If the second scan first skipped column k+1, its first k columns
   would already be unit columns. The first k entries of column k+1
   would give precisely the forbidden relation, since every remaining
   entry would be zero. This proves the second height by induction.

ScanPivot.lean also proves that a full square scan has an identity coefficient
block. The induction follows column, including the candidate search, row
swap, normalization and elimination above and below the pivot. Canonical
representatives turn the final congruences into exact word equalities.
Rows.certificate derives Extracts without assuming any output word.

### Deriving the equations and the final challenge comparison

The product endpoint uses Sessions.extractReplay. It builds the original
system and Rows.Coverage from four obligations in Sessions.ReplayFacts
and the clean logs. The proof uses the existing Secrets laws of Source.

* EquationRows and LedgerEquations transport typed point representations
  through modular linear combinations, roster aggregation, binding and
  the first challenge cache. DispatchRows and OriginalRows check every
  live transition. A share supplies a valid sparse equation and a winning
  output supplies the last equation. The integration uses the group and
  generator laws and the representations of input points.
* WinningRead and ChallengeOrigin locate the winning request and trace
  its stored representation to a live first read, including a nested
  read during binding. The range of raw challenges follows from the
  sampled tables. Entries outside the support default to zero.
* PriorUnique replays the binding and challenge monitors together.
  A clean binding log gives distinct prior residues at each prefix.
  A nonzero coordinate modulo the order then forces uniqueness of a
  qualifying record. Registration and EarlyRecords locate the actual
  registration snapshot and check both lookups given timely records.
* RosterAffine, RosterSlope and RosterGuard turn the digest and roster
  checks into a nonzero slope. If no random column can serve as a pivot,
  the canonical honest column must be the fixed second column. Its
  coefficient is one. SessionSum reindexes delivered rows by session
  number and AffineFold proves the two accumulated coefficient equations.
  ReplayCoverage combines them with the final challenge comparison.

* RosterKeys and RosterOwner use the clean aggregate point comparisons
  to rule out key reuse and recover the winning roster at the first read.
  PriorOwner proves stability of the owner lookup. ActiveColumn and
  Delivery derive an actual share row for each relevant session from
  zero nonce residuals, clean comparisons and the pivot condition.
  They trace the row to a successful finish and recover its coefficient.
  ReadTiming combines these facts with the order conditions below.
  ReplayCoverage now proves AtRead internally.
* FreshKey proves that no delivered share has the winning challenge key.
  The output port refuses a request whose roster names and message were
  already signed, while the challenge key holds the aggregate point. List
  entries and signed marks persist along the path. Without key reuse two
  cached rosters with the same nonzero aggregate have the same names. A
  delivery with the winning key would therefore have marked the winning
  names and message before the output request, which then could not win.
  A delivery cannot follow the output, since requests after it are inert.
* PriorCut proves that the binding of a delivered share in an anchored
  session was drawn before the cut, the request that first asked the
  winning challenge. Every ledger binding traces back to the live request
  that drew it fresh, and that request enters the record in the challenge
  history. A draw at the cut would have the winning challenge key, which
  FreshKey excludes. For a later draw, the zero residual in the second
  nonce column of the session makes the binding equal to a quotient of
  two coordinates of the winning row, with a nonzero denominator by the
  anchor and the clean challenge log. The binding log lists that quotient
  for every earlier challenge row, so the draw would be a recorded match.
  This step uses the clean binding log.
* SlopeCut proves the proportional coordinates. The binding of the
  delivery is in the history at the cut, so the challenge log holds its
  slope comparison. With the zero residual in the second nonce column, a
  clean challenge log forces both slope differences to vanish, of the
  aggregate roster vector and of the nonce vector. For a roster-supported
  slot the binding precedes the registration, so it is a frozen slope of
  the roster log. The aggregate difference is the weighted sum of the
  point differences, and a clean roster log then makes each point
  difference vanish. The tests compare raw coordinates, so equality
  needs the second coordinate to be reduced modulo the order.
* ListCut proves that the binding of a delivery in a roster-supported
  slot was drawn before the registration of the winning roster. The
  aggregate slope difference from SlopeCut vanishes, and the first
  coordinate of the roster vector is nonzero by the pivot and the clean
  roster log. A binding drawn at or after the registration would equal
  the quotient of the two roster coordinates, which the binding log
  lists for every registered list, including one registered by the
  drawing request itself.

### Admissible adversaries

Admissible.lean states the conditions on a live request that the
interpreter does not check. `AdmissibleAt` requires correct point
representations with coefficients reduced modulo the order in columns
1 through d, and for a fresh eligible roster distinct key names and a
nonzero logarithm modulo the order for the first key. `Admissible` asks
this of every live request of an execution. From it `factsOf` derives
all four fields of ReplayFacts, given the group laws of the tape.
`Source.admissibleEvidence` builds the product evidence from the product
model, Model.Distinct, the group laws and admissibility on the sampled
worlds. It takes no fact about a clean winning trace. The section on
protocol facts below describes the four fields, which are consequences
and no longer inputs of this endpoint.

### The instantiated endpoint

Instance.lean builds the game instead of assuming it. Its inputs are a
`Group` (order, generator, sampled points, the group operations and a
logarithm with the laws ReplayFacts.group uses), a deterministic policy
with a fuel and time bound for each adversary, an output function and a
list of oracle addresses. A world is a vector of point logarithms with a
table of oracle answers on the declared addresses. Addresses outside
the list answer zero. The file proves the source law, constructs
Selection.Model with its support, reserves, independent coins and
simulation equation, and proves the group laws on every tape.

`Instance.security` is the reduction inequality and `Instance.corollary`
the threshold statement of Corollary 1. Besides the group they take four
hypotheses on the adversary, and nothing about the reduction:

- `within`: every trial stays within the budget.
- `Covered`: on each sampled world the comparisons charge only declared
  addresses.
- `DistinctNames`: a fresh eligible roster has distinct key names, on
  every table with sampled points.
- `Admissible` on each sampled world.

Domain.lean removes two of the four. `Bounded` says every request the
policy can make has fields below a bound B and a message of length at
most M. With B at least 2^512 and above every encoded group sum, each
address charged by the four logs has fields below B, so `coveredOf`
derives `Covered` for the list `smallKeys` of all such addresses.
`distinctNamesOf` derives `DistinctNames` from distinct key names in
every request the policy can make. `boundedSecurity` and
`boundedCorollary` are the two endpoints with these replacements. Their
hypotheses on the adversary are `within`, `Bounded`, `Distinct` and
`Admissible`.

The hypotheses are satisfiable. `idleSecurity` applies the theorem to
the adversary that makes no request, for every group and budget.

For this endpoint `Rule.mem` and `Model.support` range over the sampled
tables only. Over all tables the weight address of a registration is
unbounded, so no finite address list could satisfy them.

### Protocol facts behind the endpoint

ReplayFacts.group requires field arithmetic, canonical logs of the sampled
points, and the generator and identity log laws. ReplayFacts.typed requires
correct algebraic representations of the point arguments for live requests
according to their ports. The current predicate includes inputs to rejected
requests, including a dead finish. An instantiation must check that scope.

ReplayFacts.firstKey requires a nonzero logarithm modulo the order for
the first point of each live fresh registration. In a prime-order group
this follows from nonidentity and faithful logarithms. The interpreter's
membership test alone does not imply it. This point has a random weight
even when the honest point occupies the fixed second column.

ReplayFacts.timing concerns a winning first read with zero nonce residuals.
A session is relevant when its first nonce coordinate is nonzero in some
roster point or in the challenge nonce. For each relevant session it
requires both nonce coordinates to be reduced modulo the order, in every
roster point for a roster-supported slot and in the challenge nonce
otherwise. A nested challenge has a reduced nonce by construction. A
direct challenge and a roster point carry the vector the request
supplied. Nothing else remains in this condition. The nonzero pivot
modulo the order follows in ReadTiming from the reduced first coordinate.
FreshKey, PriorCut, SlopeCut and ListCut derive the distinct challenge
key, prior membership at the cut, proportional coordinates and membership
before registration.

Model.Distinct quantifies over all product tapes and live fresh roster
registrations. It requires distinct public key names within each such
registration. The interpreter's eligibility test checks membership of
the honest key only. An instantiation must therefore justify distinctness
separately. Repeated keys can share a weight address across columns.

| Paper | What `Instance.security` still takes as a hypothesis |
| --- | --- |
| Lemma 1 | `within` and `Covered`. The source law, product model, reserves, independent coins and simulation equation are proved. |
| Lemmas 2–3 | Nothing. The rejection events are the recorded comparisons of the three logs. |
| Lemma 4 | Nothing. |
| Lemma 5 | Nothing. |
| Lemma 6 | `Group`, `DistinctNames` and `Admissible`. |

OneMore.lean proves the call bound of the one-more experiment. The
logarithm is applied to a request-dependent point only when a share is
delivered. `logCalls` shows that an accepted path delivers at most s
shares. The completion step makes further calls, which Oracle.lean
counts.

Plain.lean writes the experiment of the paper directly: each request is
answered from the four oracle functions, the live sessions and the set
of delivered pairs, with no table of earlier results. `dispatchPlain`
shows that the ledger-based handler returns the same tag, answer and
delivered set whenever its stored lists and bindings equal their
recomputation, and that it keeps them so. `realPlain` concludes that
the real experiment used in the proofs gives every adversary policy the
same requests, answers and win bit as the direct one. `plainSecurity`
restates `boundedSecurity` with the win event of the direct experiment.
`shareOnly` shows that the share function, which stands for the
logarithm oracle, is consulted only on a step that delivers a share.
`oneMoreWin` and `oneMoreSecurity` count delivered shares only and are
superseded by Oracle.lean. The four hash functions are tables fixed in
advance in both experiments.

Oracle.lean treats the logarithm as an oracle of the solver. The solver
applies it in two places: once for each delivered share, and once for
each column that the final completion fills in. `withLog t O` is the
tape whose logarithm is the function O, and `queries x` lists the points
at which the run on x applies it, in both places. `oracleLocal` shows
that an oracle agreeing with the logarithm on `queries x` gives the same
run, the same output and the same list, so the run reads the oracle
nowhere else. `oracleCalls` shows that an accepted run lists at most 2s
points, fewer than the 2s+1 challenger points. `oracleWin` is success in
the one-more experiment with every call counted, and `oracleSecurity` is
the inequality between the direct win event and `oracleWin`.

Lazy.lean relates tables fixed in advance to sampling on demand, for any
reader that asks for table entries one at a time with each choice
depending on the answers so far. `Lazy` lists the transcripts of the
experiment in which a fresh address draws a uniform value and a repeated
address returns the stored one, and `price` is the product of the widths
of a transcript's fresh draws. `lazy` shows that each such transcript
occurs on exactly a 1/price share of the tables, `eagerLazy` that every
transcript under a table is one of them, and `lazyLaw` combines the two.
An address outside the sampled set answers 0 in both, as the tables do.

Reader.lean applies this to the experiment. `Prog` is a program that
reads table entries one at a time, `Prog.reader` its next-address
function, and `Prog.transcript` shows that after as many reads as the
program's depth the transcript determines the result. `playM` is the
experiment of Plain.lean written as such a program over the four hash
tables; `evalPlay` shows that running it on a table is `Plain.play` on
the tape with those tables, and `depthPlay` bounds its reads by
fuel · (N+3). `onDemand` concludes that the run of the direct experiment
is a function of the transcript of its reads and that every transcript
has the probability that drawing each fresh entry on demand gives it.
`worldOnDemand` states this on a world of the instance, with a program
that depends on the challenger points and not on the table. The
challenger points themselves are drawn before the run in both
experiments.

Encoding.lean covers the wire encoding of the four hash inputs: a domain
prefix, a length-framed tag, the output length, and length-framed
fields, with points on 66 bytes and a list as one field of 66-byte
entries. `encodeInj` shows that two typed addresses of the stated widths
with the same encoding are equal, given four distinct tags. `compactInj`
shows that the compact point encoding determines the coordinate and the
parity. The typed game is still the object of the theorem. Nothing here
turns an algorithm that hashes arbitrary byte strings into a typed one,
and the paper claims no such transformation.

Proth.lean and Scalars.lean give a concrete group. Proth.lean proves
Proth's criterion from a pigeonhole lemma and modular squaring, with no
library, and applies it to the 521-bit number 65315 · 2^505 + 1 with
witness 3. The kernel checks the 504 squarings. It also proves that
every nonzero residue modulo a prime has an inverse. Scalars.lean takes
the integers modulo this prime, with a point encoded by its logarithm,
and proves every law of `Group`. `scalarsSecurity` is `boundedSecurity`
for this group, and `scalarsSession` is the signing-session instance
with no hypothesis on the group left. This shows the group laws are
satisfiable at the stated size. It is not secp521r1, whose order is a
different prime.

P521.lean does the same for the group order n of secp521r1.
`Modular.group` is the integers modulo any prime n with 2^528 ≤ 129 n,
and `Modular.security` is the general endpoint for it when 2^512 ≤ n.
`p521` is the order of secp521r1, with the two size conditions checked
by the kernel. `p521Security` is the reduction inequality for this
group, with no hypothesis on the order.

Pocklington.lean and Order.lean prove that n is prime. `pocklington` is
Pocklington's criterion, proved from the same pigeonhole lemma as
Proth's: N is prime if some element has order F modulo every divisor of
N, where F is a product of primes with N < F^2. The modular powers are
computed by `mpow`, squaring on the bits of the exponent, and checked by
the kernel. n − 1 is 2^3 · 7 · 11 · 1283 · 1458105463 ·
1647781915921980690468599 · q391 with q391 a 391-bit prime, and
q391 − 1 is 2 · 3^2 · 11 · 31 · 161969 · q361 with q361 a 361-bit
prime. q361 − 1 is 2 · 5 · 19 · 263 · 5449 · 15601 · 370471 ·
7427946019382605513260578233234962521 ·
15994076126984618329123851002118749004583184815459808099, and the last
two factors, of 123 and 184 bits, have product above the square root of
q361. Order.lean continues the chain below them down to primes under
100, which `small` checks by trial division: 11 applications of the
criterion in all. `secpOrderPrime` is the primality of n and
`p521Prime` restates it for `p521`. The factorizations were found
outside Lean, with PARI/GP and GMP-ECM. Lean does not trust them: each
step is checked from its witness alone.
The curve's
point arithmetic is not modelled. A point is an opaque name with
a logarithm, as everywhere in the model.

The hypotheses that remain describe the group and the adversary class.
A prime-order group gives the `Group` laws. `Admissible` is the typed
algebraic adversary with reduced coefficients and a nonidentity first
key. `Covered` and `DistinctNames` follow from `Bounded` and `Distinct`
in Domain.lean. Three instances of the hypotheses are worked out: the
adversary that makes no request, and `probeSecurity` for the adversary
that makes one direct challenge query on the generator, given room for
one challenge query in the budget. Session.lean adds `sessionSecurity`
for the adversary that opens one signing session and then sends its
finish request on the honest key alone, with the nonce points the
challenger returned. It needs one more group law, that only the
identity encoding has logarithm zero. The hardness assumption enters `Instance.corollary`
as the work bound on the solver.

Source.Remaining is the lower-level layout interface. The product
endpoint constructs it without per-index witnesses. The byte interface
and physical timing are outside this model.
