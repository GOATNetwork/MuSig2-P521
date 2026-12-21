import DigestLocal
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive
variable {u : Budget}
set_option maxHeartbeats 3000000

theorem rosterB (t s ps) : (roster t s ps).1.bindings = s.bindings := by
  cases h : s.lists (names ps) <;> simp [roster,h]

theorem chalB (t s R Q m) : (challenge t s R Q m).1.bindings = s.bindings := by
  simp only [challenge]; split <;> rfl

theorem bMissing (t s U V Q m q)
    (miss : ((binding t s U V Q m).1.bindings q).isNone = true) :
    (s.bindings q).isNone = true ∧ (U.x,V.x,Q,m) ≠ q := by
  by_cases eq : (U.x,V.x,Q,m) = q
  · subst q
    cases e : s.bindings (U.x,V.x,Q,m) <;> simp [binding,e,put] at miss
  · refine ⟨?_,eq⟩
    cases e : s.bindings (U.x,V.x,Q,m) <;>
      simpa [binding,e,put,Ne.symm eq,chalB] using miss

def bkey (t : Tape) (st : DriverState) (i : Input u) (z : Result) : BKey :=
  (i.arg.U.x,i.arg.V.x,Binding.aggregate t st i z.tag,i.arg.m)

theorem bGuard (t : Tape) (st : DriverState) (i : Input u) (q : BKey) :
    let z := answer t st i
    (z.ledger.bindings q).isNone = true →
      (st.db.bindings q).isNone = true ∧ (addsBind z.tag = 1 → bkey t st i z ≠ q) := by
  let P := fun z : Result => (z.ledger.bindings q).isNone = true →
    (st.db.bindings q).isNone = true ∧ (addsBind z.tag = 1 → bkey t st i z ≠ q)
  change P (answer t st i)
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals simp [P,addsBind,transition,bkey,Binding.aggregate,chalB,rosterB]
  all_goals
    intro miss
    have h := bMissing t _ i.arg.U i.arg.V _ i.arg.m q (by simpa using miss)
    simpa [rosterB] using h

theorem bSame (t : Tape) (s : Ledger) (U V : Point) (Q m q v) (ne : (U.x,V.x,Q,m) ≠ q) :
    binding {t with binding := put t.binding q v} s U V Q m = binding t s U V Q m := by
  have c (r k n) : challenge {t with binding := put t.binding q v} s r k n =
      challenge t s r k n := rfl
  simp only [binding,put,if_neg ne,c]

theorem bAnswer (t : Tape) (st : DriverState) (i : Input u) (q : BKey) (v : Nat)
    (ne : addsBind (answer t st i).tag = 1 → bkey t st i (answer t st i) ≠ q) :
    answer t st i = answer {t with binding := put t.binding q v} st i := by
  let t' := {t with binding := put t.binding q v}
  have reg : roster t' st.db i.arg.ps = roster t st.db i.arg.ps := rfl
  have elig : eligible t' i.arg.ps = eligible t i.arg.ps := rfl
  change _ = answer t' st i
  revert ne
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only [reg,elig]
  all_goals try exact fun _ => rfl
  case bind =>
    intro h
    have key : (i.arg.U.x,i.arg.V.x,i.arg.Q,i.arg.m) ≠ q := h rfl
    have raw : t'.binding (i.arg.U.x,i.arg.V.x,i.arg.Q,i.arg.m) =
        t.binding (i.arg.U.x,i.arg.V.x,i.arg.Q,i.arg.m) := if_neg key
    rw [raw,bSame _ _ _ _ _ _ _ _ key]
  case finish =>
    split
    · exact fun _ => rfl
    split
    · exact fun _ => rfl
    intro h
    have key : (i.arg.U.x,i.arg.V.x,(roster t st.db i.arg.ps).2.1.Q,i.arg.m) ≠ q := by
      split at h <;> exact h rfl
    rw [bSame _ _ _ _ _ _ _ _ key]
    rfl

theorem bindingLocal (t : Tape) (q : BKey) (v : Nat) :
    Local u .binding (.binding q) t {t with binding := put t.binding q v} := by
  intro st i h live miss
  have m : ((answer t st i).ledger.bindings q).isNone = true := by
    simpa only [absent,stepRequest,if_pos live,update] using miss
  obtain ⟨old,ne⟩ := bGuard t st i q m
  have a := bAnswer _ _ _ _ v ne
  refine ⟨old,by simp only [stepRequest,← a],?_⟩
  let t' := {t with binding := put t.binding q v}
  have reg : Binding.register t' st i (answer t st i).tag h =
      Binding.register t st i (answer t st i).tag h := rfl
  have agg : Binding.aggregate t' st i (answer t st i).tag =
      Binding.aggregate t st i (answer t st i).tag := rfl
  change answer t st i = answer t' st i at a
  change _ = Binding.observe t' st i (answer t' st i) h
  simp only [advanceBook,← a,Binding.observe,reg,agg]
  split
  · rename_i cond
    have key := ne (by simpa using ((Bool.and_eq_true _ _).mp cond).2)
    have raw : t'.binding (bkey t st i (answer t st i)) =
        t.binding (bkey t st i (answer t st i)) := if_neg key
    unfold bkey at raw
    simp only [Binding.nested,raw]
    rfl
  · rfl
#print axioms bindingLocal
end Audit.Finite.Selection
