import BindingLocal
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive
variable {u : Budget}
set_option maxHeartbeats 3000000

theorem rosterC (t s ps) : (roster t s ps).1.first = s.first := by
  cases e : s.lists (names ps) <;> simp [roster,e]

theorem cMissing (t s R Q m q)
    (miss : ((challenge t s R Q m).1.first q).isNone = true) :
    (s.first q).isNone = true ∧ (R.x,Q,m) ≠ q := by
  by_cases eq : (R.x,Q,m) = q
  · subst q
    cases e : s.first (R.x,Q,m) <;> simp [challenge,e,put] at miss
  · refine ⟨?_,eq⟩
    cases e : s.first (R.x,Q,m) <;> simpa [challenge,e,put,Ne.symm eq] using miss

def induced (t : Tape) (U V : Point) (Q : Nat) (m : Msg) : CKey :=
  (t.add U.x (t.mul (t.binding (U.x,V.x,Q,m)%t.n) V.x),Q,m)

theorem bFirst (t s U V Q m q)
    (miss : ((binding t s U V Q m).1.first q).isNone = true) :
    (s.first q).isNone = true ∧
      ((binding t s U V Q m).2.2 = true → induced t U V Q m ≠ q) := by
  cases e : s.bindings (U.x,V.x,Q,m) with
  | some r => simpa [binding,e] using miss
  | none =>
    simp only [binding,e] at miss ⊢
    obtain ⟨h,ne⟩ := cMissing _ _ _ _ _ _ miss
    exact ⟨h,fun _ => ne⟩

def actual (t : Tape) (st : DriverState) (i : Input u) (z : Result) :=
  let Q := Binding.aggregate t st i z.tag
  if z.nested && addsBind z.tag == 1 then induced t i.arg.U i.arg.V Q i.arg.m
  else (i.arg.U.x,Q,i.arg.m)

theorem cGuard (t : Tape) (st : DriverState) (i : Input u) (q : CKey) :
    let z := answer t st i
    (z.ledger.first q).isNone = true →
      (st.db.first q).isNone = true ∧
        ((z.nested || Binding.direct z.tag == 1) = true → actual t st i z ≠ q) := by
  let P := fun z : Result => (z.ledger.first q).isNone = true →
      (st.db.first q).isNone = true ∧
        ((z.nested || Binding.direct z.tag == 1) = true → actual t st i z ≠ q)
  change P (answer t st i)
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals simp only [P,actual,Binding.aggregate,Binding.direct,addsBind,transition]
  all_goals try exact fun h => ⟨h,by simp⟩
  all_goals try simp [rosterC]
  all_goals
    intro e
    first
    | have h := cMissing t _ i.arg.U _ i.arg.m q (by simpa using e)
      simpa [rosterC] using h
    | have h := bFirst t _ i.arg.U i.arg.V _ i.arg.m q (by simpa using e)
      rw [rosterC] at h <;> exact ⟨by simpa using h.1,fun a => by rw [if_pos a]; exact h.2 a⟩
    | have h := bFirst t _ i.arg.U i.arg.V _ i.arg.m q (by simpa using e)
      exact ⟨by simpa using h.1,fun a => by rw [if_pos a]; exact h.2 a⟩

theorem cSame (t s R Q m q v) (ne : (Point.x R,Q,m) ≠ q) :
    challenge {t with challenge := put t.challenge q v} s R Q m = challenge t s R Q m := by
  simp only [challenge,put,if_neg ne]

theorem nestedSame (t s U V Q m q v)
    (ne : (binding t s U V Q m).2.2 = true → induced t U V Q m ≠ q) :
    binding {t with challenge := put t.challenge q v} s U V Q m = binding t s U V Q m := by
  cases e : s.bindings (U.x,V.x,Q,m) with
  | some r => simp only [binding,e]
  | none =>
    have key := ne (by simp [binding,e])
    unfold induced at key
    simp [binding,e,challenge,put,key]

theorem cAnswer (t : Tape) (st : DriverState) (i : Input u) (q : CKey) (v : Nat)
    (miss : ((answer t st i).ledger.first q).isNone = true) :
    answer t st i = answer {t with challenge := put t.challenge q v} st i := by
  revert miss
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only [Challenge.rosterFixed,Challenge.eligibleFixed]
  all_goals try exact fun _ => True.intro
  all_goals try exact fun _ => rfl
  case bind =>
    intro m
    rw [nestedSame _ _ _ _ _ _ _ _ (bFirst _ _ _ _ _ _ _ m).2]
  case chal =>
    intro m
    rw [cSame _ _ _ _ _ _ _ (cMissing _ _ _ _ _ _ m).2]
  case finish =>
    split
    · exact fun _ => rfl
    split
    · exact fun _ => rfl
    intro m
    have m' : ((binding t (roster t st.db i.arg.ps).1 i.arg.U i.arg.V
        (roster t st.db i.arg.ps).2.1.Q i.arg.m).1.first q).isNone = true := by
      split at m <;> exact m
    rw [nestedSame _ _ _ _ _ _ _ _ (bFirst _ _ _ _ _ _ _ m').2]
    rfl
  case output =>
    split
    · exact fun _ => rfl
    intro m
    have m' : ((challenge t (roster t st.db i.arg.ps).1 i.arg.U
        (roster t st.db i.arg.ps).2.1.Q i.arg.m).1.first q).isNone = true := by
      split at m <;> exact m
    rw [cSame _ _ _ _ _ _ _ (cMissing _ _ _ _ _ _ m').2]

theorem cObserve (t : Tape) (st : DriverState) (i : Input u) (z : Result)
    (h : Challenge.History) (q : CKey) (v : Nat)
    (ne : (z.nested || Binding.direct z.tag == 1) = true → actual t st i z ≠ q) :
    Challenge.observe t st i z h =
      Challenge.observe {t with challenge := put t.challenge q v} st i z h := by
  let p := Challenge.prepare t st i z h
  have eq : p.key = actual t st i z := by
    unfold p actual Challenge.prepare; dsimp only; split <;> rfl
  simp only [Challenge.observe,Challenge.cutFixed]
  by_cases active : (z.nested || Binding.direct z.tag == 1) = true
  · have a := ne active
    rw [← eq] at a
    unfold p at a
    simp only [put,if_neg a]
  · have off : Challenge.active st z p = false := by simp [Challenge.active,active]
    have no : p.pending = none := by
      have z0 : z.nested = false := by cases e : z.nested <;> simp_all
      simp [p,Challenge.prepare,z0]
    unfold p at no off
    simp [no,off]

theorem challengeLocal (t : Tape) (q : CKey) (v : Nat) :
    Local u .challenge (.challenge q) t {t with challenge := put t.challenge q v} := by
  intro st i h live miss
  have m : ((answer t st i).ledger.first q).isNone = true := by
    simpa only [absent,stepRequest,if_pos live,update] using miss
  obtain ⟨old,ne⟩ := cGuard _ _ _ _ m
  have a := cAnswer _ _ _ _ v m
  refine ⟨old,by simp only [stepRequest,← a],?_⟩
  simp only [advanceBook,← a]
  exact cObserve _ _ _ _ _ _ _ ne
#print axioms challengeLocal
end Audit.Finite.Selection
