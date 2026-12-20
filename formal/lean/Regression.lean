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
end Audit.Concrete.Tests
