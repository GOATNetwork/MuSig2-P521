import LedgerEquations
namespace Audit.Finite.Rows
open Audit.Concrete
variable {u : Budget} {t : Tape}
set_option maxHeartbeats 5000000

def Effect (t : Tape) (d r : Nat) (z : Result) :=
  LedgerValid t d z.ledger ∧
    (z.tag = .share ∨ z.tag = .outWin → Good t d (z.ledger.F (r+1)))

theorem effect (sec : Secrets t) (g : GroupLaws t u) (s : DriverState)
    (h : LedgerValid t u.d s.db) (i : Input u) (rep : RepresentsInput t i)
    (lim : ∀ k ∈ s.live, 0 < k ∧ k ≤ u.s) :
    Effect t u.d s.count.x.delivered (answer t s i) := by
  rcases i with ⟨port,q,extra⟩
  simp only [RepresentsInput] at rep
  simp only [answer,dispatch,dispatchWith]
  cases port <;> simp only
  case start => exact ⟨h,by simp⟩
  case weight => exact ⟨h,by simp⟩
  case list =>
    exact ⟨(rosterValid sec g s.db h q.ps (rep.2.2 (by simp))).1,by simp⟩
  case bind =>
    exact ⟨(bindingValid sec g s.db h q.U q.V q.Q q.m
      (rep.1 (by simp)) (rep.2.1 (by simp))).1,by simp⟩
  case chal =>
    exact ⟨(challengeValid s.db h q.U q.Q q.m (rep.1 (by simp))).1,by simp⟩
  case finish =>
    split
    · exact ⟨h,by simp⟩
    rename_i live
    obtain ⟨pk,lk⟩ := lim q.k (Classical.byContradiction live)
    let r := roster t s.db q.ps
    have hr := (rosterValid sec g s.db h q.ps (rep.2.2 (by simp))).1
    split
    · exact ⟨hr,by simp⟩
    obtain ⟨hb,bb⟩ := bindingValid sec g r.1 hr q.U q.V r.2.1.Q q.m
      (rep.1 (by simp)) (rep.2.1 (by simp))
    split
    · exact ⟨hb,by simp⟩
    refine ⟨⟨hb.lists,hb.bindings,hb.first⟩,?_⟩
    intro _
    simp only [put,if_true]
    exact shareGood sec g.field (i := 2*q.k) (by omega) (by unfold Budget.d; omega)
      (Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one g.field.one)) bb
  case output =>
    let r := roster t s.db q.ps
    obtain ⟨hr,rr⟩ := rosterValid sec g s.db h q.ps (rep.2.2 (by simp))
    split
    · exact ⟨hr,by simp⟩
    obtain ⟨hc,rc,_⟩ := challengeValid r.1 hr q.U r.2.1.Q q.m (rep.1 (by simp))
    split
    · exact ⟨hc,by simp⟩
    rename_i ok
    refine ⟨⟨hc.lists,hc.bindings,hc.first⟩,?_⟩
    intro _
    simp only [put,if_true]
    simp only [bne_iff_ne,Decidable.not_not] at ok
    have good := outputGood sec g.field g.gen rc rr _ ok
    unfold outRow mix at good
    simpa only [Nat.mod_mod,Budget.p] using good
#print axioms effect
end Audit.Finite.Rows
