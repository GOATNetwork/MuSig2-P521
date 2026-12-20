import Main
namespace Audit.Exact
open Concrete
set_option maxHeartbeats 5000000

-- The terminal action distinguishes an abort during challenge setup,
-- exhausted input, failed verification, and either rank pass.
inductive Exit where
 | setup | exhausted | reject | rankFailure | solved
 deriving DecidableEq

def reason {u} (x : Path u) : Exit :=
 if identity x then .setup else
 match (boot x).pc with
 | .fetch => .exhausted
 | .reject => .reject
 | .rank => if (output x).payload.isSome then .solved else .rankFailure

def expected {u} (x : Path u) : Exit :=
 if identity x then .setup else
 if (replay x).count.x.out = 0 then .exhausted else
 if (replay x).win then
   if (outcome x).result.isSome then .solved else .rankFailure
 else .reject

theorem reasonOK {u} (x : Path u) : reason x = expected x := by
 simp only [reason,expected,bootOK,outputOK,encode,pcOf,haltImage,Option.isSome_map]
 by_cases ho : (replay x).count.x.out = 0 <;> cases hw : (replay x).win <;> simp [ho,hw]

-- This projection can be used at any prefix. It includes the live
-- roster of slots and both counters used by the next instruction.
theorem observables {u} (x : Path u) :
 val (boot x).next = (replay x).count.x.starts ∧
 val (boot x).shares = (replay x).count.x.delivered ∧
 (boot x).slots.map val = (replay x).live ∧
 load (boot x).bank = (replay x).db ∧
 (boot x).replies.map receive = (replay x).answers ∧
 reason x = expected x ∧ decodeOutput x = (outcome x).result ∧
 val (output x).extra = (outcome x).extra := by
 refine ⟨?_,?_,?_,?_,repliesOK x,reasonOK x,dataOK x,?_⟩
 all_goals simp only [bootOK,outputOK,encode,haltImage,loadStore (radix u),
   unpack (radix u),readList (radix u)]

theorem everyPrefix {u} (x : Path u) (n : Nat) :
 let y := {x with input := x.input.take n}
 boot y = encode u (replay y) ∧ reason y = expected y ∧
 (boot y).replies.map receive = (replay y).answers := by
 exact ⟨bootOK _, reasonOK _,repliesOK _⟩
#print axioms everyPrefix
#print axioms observables
end Audit.Exact
