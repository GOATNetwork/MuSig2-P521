import Operational
import Corollary
namespace Audit
set_option maxHeartbeats 4000000
open Plan
def overhead (u : Budget) := 1462+6018*u.K+344*u.p*u.K+2272*u.w*u.K+
  2416*u.p^3+u.L+2*u.d+2*u.s*(u.p+2)

-- During completion each accepted pivot uses a column, each other
-- column appends one unit equation. Failure can only shorten completion.
inductive Sweep : Nat → Nat → Nat → Prop where
 | init : Sweep 0 0 0
 | pivot {j r z} : Sweep j r z → Sweep (j+1) (r+1) z
 | skip {j r z} : Sweep j r z → Sweep (j+1) r (z+1)
theorem cols {j r z} (h : Sweep j r z) : r+z=j := by
 induction h <;> omega
inductive Finish (u : Budget) (e : Work) : Nat → Nat → Prop where
 | abort : Finish u e 0 0
 | complete {m} : Sweep u.d (e.x.delivered+1) m → Finish u e m u.d
def wire (u : Budget) (e : Work) (extra emitted : Nat) :=
 e.x.words + u.d + emitted + (e.x.delivered+extra)*(u.p+2)
theorem transport {u e m z} (v : Valid u e) (fin : Finish u e m z) :
 wire u e m z ≤ u.L+2*u.d+2*u.s*(u.p+2) := by
 have hd := (traceInv v.history)
 unfold Inv at hd
 have hf := v.fits
 unfold Budget.Fits at hf
 have hb : e.x.delivered + m ≤ 2*u.s ∧ z ≤ u.d := by
   cases fin with
   | abort => omega
   | complete h =>
     have h1 := cols h
     unfold Budget.d at h1
     omega
 have hp := Nat.mul_le_mul_right (u.p+2) hb.1
 unfold wire; omega

-- Online simulator, with an early exit allowed in each control block.
inductive Sim (u : Budget) (t : Nat) : Nat → Prop where
 | run {e m z a b c} : Run (init u.d) (t+sum 1 108) a →
     Online u e a b → u.Fits e.x → Finish u e m z →
     Run (solve u.p) b c → Sim u t (c+wire u e m z)

theorem lemma7 {u t tb} (h : Sim u t tb) : tb ≤ t+overhead u := by
 cases h with
 | @run e m z a b c start hist fits hf endRun =>
   obtain ⟨reach,hcost⟩ := account hist
   have v : Valid u e := ⟨reach.tr,fits,reach.keys,reach.nested⟩
   have x := sound start
   rw [cost1_108] at x
   have y := raw _ _ v
   rw [combine] at y
   have zz := transport v hf
   have finish := sound endRun
   unfold overhead; omega

-- Minimum existence by descent on any finite witness.
theorem least (Q : Nat → Prop) (n : Nat) (hn : Q n) :
 ∃ t, Q t ∧ ∀ j, Q j → t ≤ j := by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   by_cases h : ∃ j, j < n ∧ Q j
   · obtain ⟨j,hj,hq⟩ := h
     exact ih j hj hq
   · refine ⟨n,hn,?_⟩
     intro j hj
     exact Nat.le_of_not_lt (fun lt => h ⟨j,lt,hj⟩)

#print axioms lemma7
end Audit

-- Proof dependency report for the concrete source, lexer, and cost identity.
#print axioms Audit.linked
#print axioms Audit.allSafe
#print axioms Audit.account
#print axioms Audit.raw
#print axioms Audit.bits
