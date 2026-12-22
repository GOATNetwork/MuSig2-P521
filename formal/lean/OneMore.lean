import Session
namespace Audit.Finite
open Audit.Concrete
variable {u : Budget}

-- The logarithm is applied to a request-dependent point only when a
-- share is delivered, and `delivered` counts those. On an accepted path
-- there are at most s such calls, fewer than the 2s+1 challenger points.
theorem logCalls (x : Path u) (ok : accepted x) :
    (replay x).count.x.delivered ≤ u.s ∧ (replay x).count.x.delivered < u.d := by
  have m : Meter u (replay x) := metered _ _
  have inv := traceInv m.reach.tr
  have st : (replay x).count.x.starts ≤ u.s := ok.2.1
  have le : (replay x).count.x.delivered ≤ u.s := by
    have := inv.2.2.1
    omega
  exact ⟨le,by unfold Budget.d; omega⟩

#print axioms logCalls

end Audit.Finite
