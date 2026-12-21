import RowResidual
namespace Audit.Finite.Rows
open Audit.Concrete
set_option maxHeartbeats 3000000
variable {u : Budget}

structure Tracked (u : Budget) (s : DriverState) (idAt : Nat → Nat) : Prop where
  nd : s.live.Nodup
  live : ∀ k ∈ s.live, 0 < k ∧ k ≤ s.count.x.starts
  past : ∀ a, 0 < a → a ≤ s.count.x.delivered →
    0 < idAt a ∧ idAt a ≤ s.count.x.starts ∧ idAt a ∉ s.live
  unique : ∀ a, 0 < a → a ≤ s.count.x.delivered → ∀ b, 0 < b → b ≤ s.count.x.delivered →
    idAt a = idAt b → a = b
  even : ∀ a, 0 < a → a ≤ s.count.x.delivered → ∀ k, 0 < k → k ≤ u.s →
    s.db.F a (2*k) = unit (idAt a) k

theorem rosterF (t s ps) : (roster t s ps).1.F = s.F := by
  unfold roster; dsimp only; split <;> rfl
theorem challengeF (t s R Q m) : (challenge t s R Q m).1.F = s.F := by
  unfold challenge; dsimp only; split <;> rfl
theorem bindingF (t s U V Q m) : (binding t s U V Q m).1.F = s.F := by
  unfold binding; dsimp only; split
  · rfl
  · exact challengeF _ _ _ _ _

theorem writesF (t : Tape) (s : DriverState) (i : Input u) :
    let z := answer t s i
    (∀ a, a ≤ s.count.x.delivered → z.ledger.F a = s.db.F a) ∧
    (z.tag = .share → ∀ k, 0 < k → k ≤ u.s →
      z.ledger.F (s.count.x.delivered+1) (2*k) = unit i.arg.k k) := by
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only [rosterF,bindingF,challengeF]
  all_goals repeat' split
  all_goals simp only [rosterF,bindingF,challengeF,put,unit,Budget.p,Budget.d]
  all_goals constructor
  all_goals try (intro a ha; first | trivial | rfl | rw [if_neg (by omega)])
  all_goals try (intro e; contradiction)
  all_goals intro _ k pk lk
  all_goals simp
  all_goals repeat' split
  all_goals omega
end Audit.Finite.Rows
