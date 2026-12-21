import ChallengeLocal
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive
variable {u : Budget}
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 600

abbrev free (d : Nat) (h : Audit.Finite.History) :=
  (h.digests ++ h.weights).contains (d%2^512) = false

theorem weightGuard (t : Tape) (st : DriverState) (i : Input u)
    (h : Audit.Finite.History) (z : Result) (d : Nat)
    (miss : free d (record t st i z.tag h)) :
    free d h ∧ (z.tag = .hashW → i.arg.k ≠ d) ∧
      (RosterLog.fresh t st i z → t.digest (names i.arg.ps) ≠ d) := by
  simp only [free,record] at miss
  split at miss
  · rename_i e
    simp [free,← Bool.not_eq_true,List.contains_iff_mem] at miss
    refine ⟨?_,fun _ eq => ?_,?_⟩
    · simpa [free,← Bool.not_eq_true,List.contains_iff_mem] using And.intro miss.1 miss.2.2
    · exact miss.2.1 (by rw [eq])
    · simp [RosterLog.fresh,e,addsList,transition]
  · rename_i e
    split at miss
    · simp [free,← Bool.not_eq_true,List.contains_iff_mem] at miss
      refine ⟨?_,fun eq => False.elim (e eq),fun _ eq => ?_⟩
      · simpa [free,← Bool.not_eq_true,List.contains_iff_mem] using miss.2
      · exact miss.1 (by rw [eq])
    · rename_i no
      exact ⟨miss,fun eq => False.elim (e eq),fun fresh =>
        False.elim (no (by simp [RosterLog.fresh] at fresh; exact ⟨fresh.1.1,fresh.1.2,by simp [fresh.2]⟩))⟩

theorem weightReg (t : Tape) (st : DriverState) (i : Input u) (d p v : Nat)
    (guard : RosterLog.fresh t st i (answer t st i) → t.digest (names i.arg.ps) ≠ d)
    (list : addsList (answer t st i).tag = 1) :
    roster (reweight t d p v) st.db i.arg.ps = roster t st.db i.arg.ps := by
  cases e : st.db.lists (names i.arg.ps) with
  | some l => simp [roster,e]
  | none =>
    by_cases elig : eligible t i.arg.ps = true
    · have ne := guard (by simp [RosterLog.fresh,list,elig,e])
      simp [roster,e,reweight,ne,eligible]
    · have off : eligible (reweight t d p v) i.arg.ps ≠ true := elig
      simp [roster,e,elig,off]

theorem weightAnswer (t : Tape) (st : DriverState) (i : Input u) (d p v : Nat)
    (hw : (answer t st i).tag = .hashW → i.arg.k ≠ d)
    (reg : addsList (answer t st i).tag = 1 →
      roster (reweight t d p v) st.db i.arg.ps = roster t st.db i.arg.ps) :
    answer t st i = answer (reweight t d p v) st i := by
  have b (db U V Q m) : binding (reweight t d p v) db U V Q m = binding t db U V Q m := rfl
  have c (db U Q m) : challenge (reweight t d p v) db U Q m = challenge t db U Q m := rfl
  have e : eligible (reweight t d p v) i.arg.ps = eligible t i.arg.ps := rfl
  revert hw reg
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only [b,c,e]
  all_goals try exact fun _ _ => True.intro
  all_goals try exact fun _ _ => rfl
  case weight =>
    intro h _
    have ne := h trivial
    simp [reweight,ne]
  case list =>
    intro _ r
    rw [r rfl]; rfl
  case finish =>
    split
    · exact fun _ _ => rfl
    intro _ r
    have a : roster (reweight t d p v) st.db i.arg.ps = roster t st.db i.arg.ps := by
      apply r
      repeat' split
      all_goals rfl
    rw [a]; rfl
  case output =>
    intro _ r
    have a : roster (reweight t d p v) st.db i.arg.ps = roster t st.db i.arg.ps := by
      apply r
      repeat' split
      all_goals rfl
    rw [a]; rfl

theorem weightObserve (t : Tape) (st : DriverState) (i : Input u) (d p v : Nat)
    (h : RosterLog.Book) (z : Result)
    (bound : z.nested.toNat ≤ addsBind z.tag)
    (guard : RosterLog.fresh t st i z → t.digest (names i.arg.ps) ≠ d)
    (reg : addsList z.tag = 1 →
      roster (reweight t d p v) st.db i.arg.ps = roster t st.db i.arg.ps) :
    RosterLog.observe t st i z h = RosterLog.observe (reweight t d p v) st i z h := by
  let s := reweight t d p v
  change addsList z.tag = 1 → roster s st.db i.arg.ps = roster t st.db i.arg.ps at reg
  have el : eligible s i.arg.ps = eligible t i.arg.ps := rfl
  have fr : RosterLog.fresh s st i z = RosterLog.fresh t st i z := rfl
  have rg : Challenge.register s st i z.tag h.hist = Challenge.register t st i z.tag h.hist := by
    by_cases l : addsList z.tag = 1
    · simp only [Challenge.register,el,reg l]; rfl
    · simp [Challenge.register,l]
  have hist : Challenge.observe t st i z h.hist = Challenge.observe s st i z h.hist ∧
      (if z.nested || Binding.direct z.tag == 1 then [Binding.aggregate t st i z.tag] else []) =
      (if z.nested || Binding.direct z.tag == 1 then [Binding.aggregate s st i z.tag] else []) := by
    by_cases useQ : addsList z.tag = 1 ∨ z.tag = .hashB ∨ z.tag = .hashC
    · have aq : Binding.aggregate s st i z.tag = Binding.aggregate t st i z.tag := by
        rcases useQ with l|e
        · simp only [Binding.aggregate,reg l]
        · simp [Binding.aggregate,e]
      have pr : Challenge.prepare s st i z h.hist = Challenge.prepare t st i z h.hist := by
        simp only [Challenge.prepare,aq,rg]; rfl
      simp only [Challenge.observe,pr,aq]
      exact ⟨rfl,trivial⟩
    · have inactive : z.nested = false ∧ Binding.direct z.tag = 0 := by
        cases en : z.nested <;> cases e : z.tag <;>
          simp [e,en,addsList,addsBind,transition,Binding.direct,Bool.toNat] at useQ bound ⊢
      simp [Challenge.observe,Challenge.active,Challenge.prepare,rg,inactive.1,inactive.2]
  change _ = RosterLog.observe s st i z h
  simp only [RosterLog.observe,hist.1,hist.2,fr]
  by_cases f : RosterLog.fresh t st i z = true
  · have l := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp f).1).1
    have col : RosterLog.columns s i.arg.ps = RosterLog.columns t i.arg.ps := by
      simp [RosterLog.columns,s,reweight,guard f]
    simp only [reg (eq_of_beq l),col]
    rfl
  · simp only [f,if_false,false_and]; rfl

theorem weightLocal (t : Tape) (d p v : Nat) :
    Local u .roster (.weight d p) t (reweight t d p v) := by
  intro st i h live miss
  change RosterLog.Book at h
  obtain ⟨old,hw,guard⟩ := weightGuard t st i h.seen (answer t st i) d miss
  have reg := weightReg t st i d p v guard
  have a := weightAnswer t st i d p v hw reg
  refine ⟨old,by simp only [stepRequest,a],?_⟩
  simp only [advanceBook,← a]
  exact weightObserve t st i d p v h _
    (casesOK t st.db st.live st.count.x.starts st.count.x.delivered i.port i.arg).2.2 guard reg
#print axioms weightLocal
end Audit.Finite.Selection
