import Std
namespace Audit
-- Arbitrary ordered success scale. cut is the adjusted threshold.
-- The crossing condition is the exact interface to Theorem 1.
structure Premise (A B P : Type) [LE P] where
  ta : A → Nat
  tb : B → Nat
  adv : A → P
  success : B → P
  half : P
  cut : P
  T : Nat
  R : Nat
  output : ∀ a, 1 ≤ ta a
  solver : A → B
  reduction : ∀ a, half ≤ adv a → cut ≤ success (solver a)
  work : ∀ a, tb (solver a) ≤ ta a + R
  hardness : ∀ b, tb b < T → ¬ cut ≤ success b

variable {A B P : Type} [LE P] (g : Premise A B P)
def lower := max 1 (g.T - g.R)
theorem pointwise (a : A) (ha : g.half ≤ g.adv a) : lower g ≤ g.ta a := by
 have h : g.T ≤ g.tb (g.solver a) := by
   apply Nat.le_of_not_lt; intro hn
   exact g.hardness _ hn (g.reduction a ha)
 have := g.work a
 have := g.output a
 unfold lower; omega

-- An empty class has no finite work, hence satisfies every threshold.
def AtLeast (n : Nat) := ∀ a, g.half ≤ g.adv a → n ≤ g.ta a
def IsInf (t : Nat) := AtLeast g t ∧ ∀ n, AtLeast g n → n ≤ t
theorem infimum {t} (h : IsInf g t) : lower g ≤ t :=
 h.2 _ (pointwise g)
theorem empty (h : ∀ a, ¬ g.half ≤ g.adv a) (n) : AtLeast g n :=
 fun a ha => False.elim ((h a) ha)
theorem bits {t} (h : IsInf g t) : (lower g).log2 ≤ t.log2 := by
 have hp : 1 ≤ lower g := by unfold lower; omega
 have ht := infimum g h
 exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) ht)
theorem whole (k : Nat) (hk : 2^k + g.R ≤ g.T) : AtLeast g (2^k) := by
 intro a ha
 have hh := pointwise g a ha
 unfold lower at hh; omega
end Audit
