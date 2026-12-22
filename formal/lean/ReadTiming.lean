import SlopeCut
namespace Audit.Finite.Rows.Sessions
open Audit.Concrete RosterProof
variable {u : Budget}
set_option exponentiation.threshold 600
set_option maxHeartbeats 2000000

-- This condition concerns only actual share deliveries. It does not
-- select a row, identify an owner or state a coefficient equality.
-- That a delivery has another challenge key is proved in FreshKey.
-- That its binding was drawn before the cut is proved in PriorCut.
-- Proportional coordinates are proved in SlopeCut. They need the second
-- coordinate of the session to be reduced modulo the order.
def Order (x : Path u) (p : Challenge.Cut) (l : Challenge.Registered) :=
  ∀ j < u.s, let a := 2*j+2
    (Challenge.inK l a = true ∨ p.nonce a ≠ 0) →
    Anchor p l a ∧
    (if Challenge.inK l a then ∀ v ∈ l.points, v (a+1) < p.n else p.nonce (a+1) < p.n) ∧
    ∀ (w : Challenge.Prior) (r : Roster), Delivery x j w r →
      Challenge.inK l a → BeforeList x l w

def Timing (x : Path u) (ok : accepted x) (one : 1 < x.tape.n) :=
  (∀ c (pc : 0 < c) (lc : c ≤ u.d), 1 < c →
    terminalCoeff x ok one c pc lc = 0) →
  ∀ (xs ys : List (Input u)) (i : Input u) (r : Roster),
    let cut := Challenge.before x xs i
    let p := cut.1
    selected x = xs ++ i::ys → (process x.tape xs).count.x.out = 0 → cut.2 = true →
    Output x p.key r → FinalRow u x.tape (replay x) p.key p.nonce r →
    ∀ l, Challenge.known p p.key.2.1 = some l → l.l = r → Order x p l

theorem chronological (x : Path u) (ok : accepted x) (ar : Arithmetic x.tape)
    (nr : NoReuse x) (short : Short x) (raw : ∀ key, x.tape.challenge key < 2^256)
    (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (clean : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j)
    (bind : ¬ ∃ j, matchesAt x.tape.n (Binding.log x) j)
    (ch : ¬ ∃ j, matchesAt (2^256) (Challenge.log x) j)
    (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (active : (Challenge.before x xs i).2 = true)
    (p : Challenge.Cut) (ep : p = (Challenge.before x xs i).1)
    (l : Challenge.Registered) (known : Challenge.known p p.key.2.1 = some l)
    (agree : Agrees x p l) (won : Roster) (out : Output x p.key won)
    (zero : ∀ c (pc : 0 < c) (lc : c ≤ u.d), 1 < c → terminalCoeff x ok ar.one c pc lc = 0)
    (times : Order x p l) : Timely x p l := by
  intro j lj a needed
  obtain ⟨anchor,canon,prior⟩ := times j lj needed
  obtain ⟨k,hk,slotEq⟩ := support x ok ar digest clean ch short xs ys i part live active
    p ep l known agree j lj anchor (zero _ _ _ (by omega))
  obtain ⟨w,r,del,prod,row⟩ := slotRow x k hk
  rw [slotEq] at del prod row
  have coord : mat x (k+1) (2*j+3) = w.b := by
    rw [row _ (by omega) (by unfold Budget.p Budget.d; omega) (by omega),if_pos rfl]
  have hw := priorBeforeCut x ok ar nr short raw digest clean bind ch xs ys i part live active
    p ep l known agree won out j lj anchor (zero _ _ _ (by omega)) k hk slotEq w r del coord
  have early := prior w r del
  have se := slopeOfZero x ok ar.one j lj k hk slotEq (zero _ _ _ (by omega))
  rw [coord] at se
  have slope := proportional x ar digest clean ch short xs ys i part live active
    p ep l known agree j lj w hw se canon early
  have ne := deliveryKey x nr p.key won out j w r del
  obtain ⟨o,own,ro⟩ := deliveryFind x nr j w r del
  subst p
  rw [knownFrozen x nr xs ys i part live w hw] at own
  refine ⟨anchor,w,hw,?_,o,own,?_,fun h =>
    earlyOfMem x nr xs ys i part live l w hw o own (early h)⟩
  · exact Bool.and_eq_true_iff.mpr ⟨by simp [ne,own],slope⟩
  · rw [ro,(cutOps x xs i).1,← prod,Nat.mod_mod]

#print axioms chronological
end Audit.Finite.Rows.Sessions
