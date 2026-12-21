import FirstRead
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive
variable {u : Budget}
set_option exponentiation.threshold 600
set_option maxHeartbeats 3000000

theorem bindingLists (t s U V Q m) :
    (binding t s U V Q m).1.lists = s.lists := by
  simp only [binding,challenge]
  split
  · rfl
  · split <;> rfl

theorem chalLists (t s R Q m) : (challenge t s R Q m).1.lists = s.lists := by
  simp only [challenge]; split <;> rfl

theorem listEffect (t : Tape) (st : DriverState) (i : Input u) :
    (answer t st i).ledger.lists =
      if addsList (answer t st i).tag = 1 then (roster t st.db i.arg.ps).1.lists
      else st.db.lists := by
  let P := fun z : Result => z.ledger.lists =
    if addsList z.tag = 1 then (roster t st.db i.arg.ps).1.lists else st.db.lists
  change P (answer t st i)
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals simp [P,bindingLists,chalLists,addsList,transition]

theorem digestMiss (t : Tape) (st : DriverState) (i : Input u) (q : LKey)
    (miss : ((answer t st i).ledger.lists q).isNone = true) :
    (st.db.lists q).isNone = true ∧ (addsList (answer t st i).tag = 1 → names i.arg.ps ≠ q) := by
  rw [listEffect] at miss
  split at miss
  · by_cases e : names i.arg.ps = q
    · subst q
      cases z : st.db.lists (names i.arg.ps) <;> simp [roster,z,put] at miss
    · refine ⟨?_,fun _ => e⟩
      cases z : st.db.lists (names i.arg.ps) <;>
        simpa [roster,z,put,Ne.symm e] using miss
  · rename_i no
    exact ⟨miss,fun h => False.elim (no h)⟩

theorem digestAnswer (t : Tape) (st : DriverState) (i : Input u) (q : LKey) (v : Nat)
    (ne : addsList (answer t st i).tag = 1 → names i.arg.ps ≠ q) :
    answer t st i = answer {t with digest := put t.digest q v} st i := by
  let t' := {t with digest := put t.digest q v}
  by_cases eq : names i.arg.ps = q
  · have no : addsList (answer t st i).tag ≠ 1 := fun e => ne e eq
    revert no
    simp only [answer,dispatch,dispatchWith]
    cases i.port <;> simp only
    all_goals try exact fun _ => rfl
    all_goals repeat' split
    all_goals simp [addsList,transition]
  have reg : roster t' st.db i.arg.ps = roster t st.db i.arg.ps := by
    simp [roster,t',put,eq,eligible]
  have b (db U V Q m) : binding t' db U V Q m = binding t db U V Q m := rfl
  have c (db U Q m) : challenge t' db U Q m = challenge t db U Q m := rfl
  have d : t'.digest (names i.arg.ps) = t.digest (names i.arg.ps) := if_neg eq
  change _ = answer t' st i
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only [reg,b,c,d] <;> rfl

theorem digestLocal (t : Tape) (q : LKey) (v : Nat) :
    Local u .digest (.digest q) t {t with digest := put t.digest q v} := by
  intro st i h live miss
  have m : ((answer t st i).ledger.lists q).isNone = true := by
    simpa only [absent,stepRequest,if_pos live,update] using miss
  obtain ⟨old,ne⟩ := digestMiss _ _ _ _ m
  have a := digestAnswer _ _ _ _ v ne
  refine ⟨old,by simp only [stepRequest,← a],?_⟩
  simp only [advanceBook,← a,record]
  split
  · rfl
  · have e : eligible {t with digest := put t.digest q v} i.arg.ps = eligible t i.arg.ps := rfl
    rw [e]
    split
    · rename_i cond
      simp [put,ne cond.1]
    · rfl
#print axioms digestLocal
end Audit.Finite.Selection
