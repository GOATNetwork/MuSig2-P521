import FinalCheck
import Main
namespace Audit.Concrete.Tests
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
-- Tiny deterministic example for functional regression, no security claim.
def u : Budget := ⟨1,500,2,2,2,2,2,1056,by decide,by decide⟩
def t : Tape := ⟨7,1,fun x y => (x+y)%7, fun x y => (x*y)%7,
 fun x => x^5%7,id,id,fun _ => 4,fun _ _ => 1,fun _ => 1,fun _ => 1⟩
def a : Packet u :=
 { ps := [⟨1,unit 1⟩,⟨2,fun j => if j=0 then 2 else 0⟩], size := by decide,
   m := [1], U := ⟨1,unit 0⟩, V := ⟨2,fun j => if j=0 then 2 else 0⟩,
   Q := 3, k := 1, sig := 4 }
def q (p : Port) (arg : Packet u := a) : Input u := ⟨p,arg,0⟩
def trial (qs : List (Input u)) : Path u := ⟨t,qs,20⟩
def winner := trial [q .output]
def repeated := trial [q .start,q .finish,q .finish,q .output]
def cache := trial [q .bind,q .bind,q .chal,q .list,q .list,q .weight]
def early := trial [q .start,q .finish {a with U := ⟨0,unit 0⟩},q .finish]
def late := trial [q .start,q .finish {a with V := ⟨6,unit 0⟩}]
def pre : Path u := {winner with tape := {t with Y := fun _ => 0}}
def deficient := trial [q .output {a with U := ⟨1,fun j => if j=1 then 6 else
  if j=0 then 2 else 0⟩}]
example : (replay winner).win = true := by decide +kernel
example : (outcome winner).result = some [1,2,3] := by decide +kernel
example : (replay repeated).count.x.delivered = 1 ∧ (replay repeated).win = false := by decide +kernel
example : (replay cache).count.nested = 1 ∧ (replay cache).count.keys = 2 := by decide +kernel
example : (replay early).count.x.binds = 0 ∧ (replay early).live = [] := by decide +kernel
example : (replay late).count.nested = 1 ∧ (replay late).count.x.delivered = 0 := by decide +kernel
example : (replay pre).count.x.q = 0 := by decide +kernel
example : (replay deficient).win = true ∧ (outcome deficient).result = none := by decide +kernel
example : (replay (trial [q .output,q .start])).count.x.starts = 0 := by decide +kernel
example : transcriptCost winner ≤ winner.time + overhead u :=
 lemma7_concrete winner (by unfold accepted Budget.Fits; decide +kernel)

-- Check the twelve branch prefixes against the instruction listings.
example : driverFee 0 .start = paid 8 11 := by decide +kernel
example : driverFee 0 .dead = paid 8 13 := by decide +kernel
example : driverFee 0 .hashL = paid 8 17 := by decide +kernel
example : driverFee 0 .hashW = paid 8 18 := by decide +kernel
example : driverFee 0 .hashB = paid 8 20 := by decide +kernel
example : driverFee 0 .hashC = paid 8 22 := by decide +kernel
example : driverFee 0 .before = paid 8 26 := by decide +kernel
example : driverFee 0 .after = paid 8 28 := by decide +kernel
example : driverFee 0 .share = paid 8 32 := by decide +kernel
example : driverFee 0 .outEarly = paid 8 33 := by decide +kernel
example : driverFee 0 .outFail = paid 8 35 := by decide +kernel
example (d : Nat) : driverFee d .outWin = paid 8 36 + 2*paid 37 37 + d*(2*paid 37 37 + paid 38 38) + paid 39 39 := by simp [driverFee]
-- Executable regression tests of the target. No proof uses these checks.
open Audit.Exact
#guard decodeOutput winner == some [1,2,3]
#guard decide ((boot repeated).pc = .reject) && (boot repeated).slots.isEmpty
#guard val (boot repeated).shares == 1
#guard ((boot late).bank.first (0,3,[1])).isSome
#guard (boot pre).replies.isEmpty
#guard (decodeOutput deficient).isNone
-- Kernel-checked consequences, in addition to the direct runtime tests.
example : decodeOutput winner = some [1,2,3] := by
 rw [dataOK]; decide +kernel
example : val (boot repeated).shares = 1 := by
 rw [bootOK]; simp only [encode,unpack (radix u)]; decide +kernel
example : decodeOutput deficient = none := by
 rw [dataOK]; decide +kernel

-- Exercise the proof on a winning trace, including the two added rows.
open Audit.Finite
private theorem smallField : Rows.Field t u.d := by
  constructor
  · decide
  · intro x hx ne
    change x < 7 at hx
    have e : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro j _ h
    change j ≤ 3 at h
    change j < 7
    omega

example : Extracts winner := by
  apply Rows.certificate (ok := by unfold accepted Budget.Fits; decide +kernel)
  refine ⟨smallField,?_,?_⟩
  · intro i p l
    change i ≤ 1 at l
    obtain rfl : i = 1 := by omega
    constructor
    · unfold Rows.Valid; decide +kernel
    · intro j hj lj
      change j ≤ 4 at lj
      have e : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases e with rfl|rfl|rfl|rfl <;> decide +kernel
  · refine ⟨1,by decide,by decide,?_⟩
    decide +kernel

example : ¬ Rows.Inputs deficient (by unfold accepted Budget.Fits; decide +kernel) := by
  intro h
  have fail : (scan deficient.tape ((replay deficient).count.x.delivered+1)
      (replay deficient).db.F u.d).h ≠ (replay deficient).count.x.delivered+1 := by
    decide +kernel
  exact fail (Rows.firstHeight deficient h)

-- The first pivot requires a swap. The second pivot clears a nonzero
-- coefficient above it, and the right hand side must change with it.
private def swapRows : Matrix := fun i j =>
  if i = 1 then (if j = 1 then 0 else if j = 2 then 2 else 4)
  else (if j = 1 then 3 else if j = 2 then 1 else 5)

example : (scan t 2 swapRows 2).h = 2 ∧
    (scan t 2 swapRows 2).A 1 3 = 1 ∧ (scan t 2 swapRows 2).A 2 3 = 2 := by
  decide +kernel

-- A pivot between two gaps. The deliberately noncanonical right hand
-- side is outside the rank theorem's coefficient block.
private def middle : DriverState :=
  {db := {F := fun _ c => if c = 4 then 99 else unit 2 c}}

example : (scan t 1 middle.db.F u.d).missing = [3,1] := by decide +kernel

example : (scan t u.d (complete u t middle (scan t 1 middle.db.F u.d).missing) u.d).h = u.d := by
  apply Rows.secondFull (u := u) middle ⟨smallField.one,smallField.inv⟩
  · intro _ _ _ c _ lc
    change c ≤ 3 at lc
    change (if c = 4 then 99 else unit 2 c) < 7
    simp only [if_neg (show c ≠ 4 by omega),unit]
    split <;> decide
  · decide +kernel

-- A real delivery, a redundant finish and a win on a distinct message.
private def finalRequest := q .output {a with m := [1,1]}
private def history := [q .start,q .finish,q .finish]
private def deliveredWin := trial (history ++ [finalRequest])
private theorem withinWin : accepted deliveredWin := by
  unfold accepted Budget.Fits; decide +kernel

example : (replay deliveredWin).win = true ∧
    (Rows.replayPorts deliveredWin withinWin).key 1 = 2 := by decide +kernel

private theorem covered : Rows.Coverage deliveredWin withinWin smallField.one := by
  intro _
  let l : Challenge.Registered := ⟨(roster t {} a.ps).2.1, [unit 1,fun j => if j=0 then 2 else 0]⟩
  refine ⟨history,[],finalRequest,l,0,1,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | rfl | decide +kernel

private theorem noMatch : ¬ ∃ j, matchesAt (2^256) (Challenge.log deliveredWin) j := by
  rintro ⟨j,z,h,e⟩
  have all : (Challenge.log deliveredWin).all (fun a => a.raw % 2^256 != a.target) := by
    decide +kernel
  have miss := List.all_eq_true.mp all z (List.mem_of_getElem? h)
  simp [e] at miss

example : Extracts deliveredWin := by
  apply Rows.checkedCertificate deliveredWin (ok := withinWin) (by intro key; change 1 % 2^256 < 7; decide) noMatch
  refine ⟨smallField,?_,covered⟩
  intro i pi li
  change i ≤ 2 at li
  have e : i = 1 ∨ i = 2 := by omega
  rcases e with rfl|rfl <;> constructor
  all_goals try (unfold Rows.Valid; decide +kernel)
  all_goals
    intro c pc lc
    change c ≤ 4 at lc
    have h : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

-- Session numbers and delivery positions differ when finishes reorder.
private def two : Budget := {u with s := 2}
private def pkt (k : Nat) : Packet two := {a with k := k}
private def reordered : Path two :=
  ⟨t,[⟨.start,pkt 1,0⟩,⟨.start,pkt 2,0⟩,⟨.finish,pkt 2,0⟩,
      ⟨.finish,pkt 2,0⟩,⟨.finish,pkt 1,0⟩],20⟩
private theorem fitsTwo : accepted reordered := by
  unfold accepted Budget.Fits; decide +kernel
example : (replay reordered).count.x.delivered = 2 ∧
    (Rows.replayPorts reordered fitsTwo).key 1 = 4 ∧
    (Rows.replayPorts reordered fitsTwo).key 2 = 2 := by decide +kernel
end Audit.Concrete.Tests
