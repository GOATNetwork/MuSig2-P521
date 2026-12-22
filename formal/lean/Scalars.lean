import Session
import Proth
namespace Audit.Finite.Instance
open Audit.Concrete Audit.Exact Adaptive Domain Proth
open scoped Classical
noncomputable section

-- The integers modulo the Proth prime as a group in the sense of
-- Instance.lean. A point is encoded by its logarithm and the identity
-- by zero. An encoding outside the range stands for the generator.
def enc (P : Nat) : Nat := if P < order then P else 1

def recip (a : Nat) : Nat :=
  if h : ∃ x, a*x % order = 1 then Classical.choose h else 0

theorem orderOne : 1 < order := orderPrime.1

theorem encLt (x : Nat) (h : x < order) : enc x = x := if_pos h
theorem encGe (x : Nat) (h : ¬ x < order) : enc x = 1 := if_neg h

def scalars : Group where
  n := order
  one := orderOne
  span := orderSpan
  G := 1
  add := fun P Q => (enc P + enc Q) % order
  mul := fun b P => (b * enc P) % order
  inv := recip
  log := enc
  inverse := by
    intro a lt ne
    have h := inverse order a orderPrime (Nat.pos_of_ne_zero ne) lt
    unfold recip
    rw [dif_pos h]
    exact Classical.choose_spec h
  logAdd := by
    intro P Q
    exact encLt _ (Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one orderOne))
  logMul := by
    intro b P
    exact encLt _ (Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one orderOne))
  small := by
    intro P
    by_cases c : P < order
    · rw [encLt P c]; exact c
    · rw [encGe P c]; exact orderOne
  gen := encLt 1 orderOne
  zero := encLt 0 (Nat.lt_trans Nat.zero_lt_one orderOne)

theorem scalarsAdd (P Q : Nat) : scalars.add P Q < order :=
  Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one orderOne)

theorem scalarsFaithful (P : Nat) (h : scalars.log P = 0) : P = 0 := by
  have h' : enc P = 0 := h
  by_cases c : P < order
  · rw [encLt P c] at h'; exact h'
  · rw [encGe P c] at h'; exact absurd h' Nat.one_ne_zero

variable (u : Budget) {A : Type} (fuel time : A → Nat) (output : ∀ a, 1 ≤ time a)

-- The reduction inequality for a concrete group of 521 bits and the
-- adversary that opens and closes one signing session.
theorem scalarsSession (M : Nat) (hs : 1 ≤ u.s) (hL : 3*u.p+12 ≤ u.L) (a : A) :
    let G := (source scalars u (session u order) fuel time output (smallKeys order M u.N)).game
      (law scalars u (session u order) fuel time output (smallKeys order M u.N)
        (sessionWithin scalars u fuel time output order hs hL _))
    G.family.shift (G.family.probability (G.family.realWin a)) ≤
      G.family.probability (fun w => recovered (G.run a w)) :=
  sessionSecurity scalars u fuel time output order M orderBig scalarsAdd scalarsFaithful hs hL a

#print axioms scalarsSession

-- The general endpoint for this group. Only conditions on the adversary remain.
theorem scalarsSecurity (pol : A → Policy u) (M : Nat)
    (within : ∀ a w, accepted ((source scalars u pol fuel time output
      (smallKeys order M u.N)).trial a w).path)
    (a : A) (bd : Bounded u pol order M a) (ds : Distinct u pol a)
    (adm : ∀ w, Sampled scalars u (smallKeys order M u.N) w →
      Rows.Sessions.Admissible (run scalars u pol fuel time a w)) :
    let G := (source scalars u pol fuel time output (smallKeys order M u.N)).game
      (law scalars u pol fuel time output (smallKeys order M u.N) within)
    G.family.shift (G.family.probability (G.family.realWin a)) ≤
      G.family.probability (fun w => recovered (G.run a w)) :=
  boundedSecurity scalars u pol fuel time output order M orderBig scalarsAdd within a bd ds adm

#print axioms scalarsSecurity
end
end Audit.Finite.Instance
