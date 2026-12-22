import Session
import Proth
import Order
set_option exponentiation.threshold 600
namespace Audit.Finite.Instance
open Audit.Concrete Audit.Exact Adaptive Domain Proth
open scoped Classical
noncomputable section

-- The integers modulo any prime of the right size as a group in the
-- sense of Instance.lean, and then modulo the group order of secp521r1.
-- A point is named by its logarithm, the identity by zero, and a name
-- outside the range stands for the generator.
namespace Modular
variable (n : Nat)

def enc (P : Nat) : Nat := if P < n then P else 1

def recip (a : Nat) : Nat :=
  if h : ∃ x, a*x % n = 1 then Classical.choose h else 0

variable {n}
theorem encLt (x : Nat) (h : x < n) : enc n x = x := if_pos h
theorem encGe (x : Nat) (h : ¬ x < n) : enc n x = 1 := if_neg h
variable (n)

def group (pr : Prime n) (span : 2^528 ≤ 129*n) : Group where
  n := n
  one := pr.1
  span := span
  G := 1
  add := fun P Q => (enc n P + enc n Q) % n
  mul := fun b P => (b * enc n P) % n
  inv := recip n
  log := enc n
  inverse := by
    intro a lt ne
    have h := inverse n a pr (Nat.pos_of_ne_zero ne) lt
    unfold recip
    rw [dif_pos h]
    exact Classical.choose_spec h
  logAdd := by
    intro P Q
    exact encLt _ (Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one pr.1))
  logMul := by
    intro b P
    exact encLt _ (Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one pr.1))
  small := by
    intro P
    by_cases c : P < n
    · rw [encLt P c]; exact c
    · rw [encGe P c]; exact pr.1
  gen := encLt 1 pr.1
  zero := encLt 0 (Nat.lt_trans Nat.zero_lt_one pr.1)

theorem groupAdd (pr : Prime n) (span : 2^528 ≤ 129*n) (P Q : Nat) :
    (group n pr span).add P Q < n :=
  Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one pr.1)

variable (u : Budget) {A : Type} (fuel time : A → Nat) (output : ∀ a, 1 ≤ time a)

-- The general endpoint for the group modulo a prime n of at least 512
-- bits with 2^528 ≤ 129 n. Only conditions on the adversary remain.
theorem security (pr : Prime n) (span : 2^528 ≤ 129*n) (big : 2^512 ≤ n)
    (pol : A → Policy u) (M : Nat)
    (within : ∀ a w, accepted ((source (group n pr span) u pol fuel time output
      (smallKeys n M u.N)).trial a w).path)
    (a : A) (bd : Bounded u pol n M a) (ds : Distinct u pol a)
    (adm : ∀ w, Sampled (group n pr span) u (smallKeys n M u.N) w →
      Rows.Sessions.Admissible (run (group n pr span) u pol fuel time a w)) :
    let G := (source (group n pr span) u pol fuel time output (smallKeys n M u.N)).game
      (law (group n pr span) u pol fuel time output (smallKeys n M u.N) within)
    G.family.shift (G.family.probability (G.family.realWin a)) ≤
      G.family.probability (fun w => recovered (G.run a w)) :=
  boundedSecurity (group n pr span) u pol fuel time output n M big (groupAdd n pr span)
    within a bd ds adm

#print axioms security
end Modular

-- The group order of secp521r1.
def p521 : Nat :=
  6864797660130609714981900799081393217269435300143305409394463459185543183397655394245057746333217197532963996371363321113864768612440380340372808892707005449

theorem p521Span : 2^528 ≤ 129*p521 := by decide +kernel

theorem p521Big : 2^512 ≤ p521 := by decide +kernel

theorem p521Bits : p521 < 2^521 ∧ 2^520 ≤ p521 := by decide +kernel

-- The order is prime if the 361-bit number q361 is: two Pocklington
-- steps, checked by the kernel.
theorem p521PrimeOf (h : Prime q361) : Prime p521 := orderOf h

attribute [irreducible] p521

variable (u : Budget) {A : Type} (fuel time : A → Nat) (output : ∀ a, 1 ≤ time a)

-- The reduction inequality for the scalars of secp521r1. The primality
-- of its group order is a hypothesis: it is not proved here.
theorem p521Security (pr : Prime p521) (pol : A → Policy u) (M : Nat)
    (within : ∀ a w, accepted ((source (Modular.group p521 pr p521Span) u pol fuel time output
      (smallKeys p521 M u.N)).trial a w).path)
    (a : A) (bd : Bounded u pol p521 M a) (ds : Distinct u pol a)
    (adm : ∀ w, Sampled (Modular.group p521 pr p521Span) u (smallKeys p521 M u.N) w →
      Rows.Sessions.Admissible (run (Modular.group p521 pr p521Span) u pol fuel time a w)) :
    let G := (source (Modular.group p521 pr p521Span) u pol fuel time output
      (smallKeys p521 M u.N)).game
      (law (Modular.group p521 pr p521Span) u pol fuel time output (smallKeys p521 M u.N) within)
    G.family.shift (G.family.probability (G.family.realWin a)) ≤
      G.family.probability (fun w => recovered (G.run a w)) :=
  Modular.security p521 u fuel time output pr p521Span p521Big pol M within a bd ds adm

#print axioms p521Security
end
end Audit.Finite.Instance
