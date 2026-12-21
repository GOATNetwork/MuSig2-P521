import Probability
namespace Audit.Finite
open scoped Classical
noncomputable section
variable {W : Type}

-- First coordinate is an independent fallback sampled from the good
-- sublist. The second coordinate is an unconditional simulator world.
def pairs (ys xs : List W) := ys.flatMap (fun y => xs.map (Prod.mk y))
def chooseReal (ok : W → Bool) (p : W × W) := if ok p.2 then p.2 else p.1

theorem addMass (xs ys : List W) (E : W → Prop) :
    mass (xs ++ ys) E = mass xs E + mass ys E := by simp [mass]

theorem simMarginal (ys xs : List W) (E : W → Prop) :
    mass (pairs ys xs) (fun p => E p.2) = ys.length * mass xs E := by
  induction ys with
  | nil => simp [pairs,mass]
  | cons y ys ih =>
    rw [show pairs (y::ys) xs = xs.map (Prod.mk y) ++ pairs ys xs by rfl,
      addMass,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp [mass,List.filter_map,Function.comp_def]

theorem oneFallback (y : W) (xs : List W) (ok : W → Bool) (E : W → Prop) :
    mass (xs.map (Prod.mk y)) (fun p => E (chooseReal ok p)) =
    mass (xs.filter ok) E + (if E y then (xs.filter (fun w => !(ok w))).length else 0) := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    unfold mass at *
    cases h : ok x <;> by_cases he : E y <;> by_cases hx : E x <;>
      simp [chooseReal,h,he,hx] at * <;> omega

theorem realCount (ys xs : List W) (ok : W → Bool) (E : W → Prop) :
    mass (pairs ys xs) (fun p => E (chooseReal ok p)) =
    ys.length * mass (xs.filter ok) E +
      mass ys E * (xs.filter (fun w => !(ok w))).length := by
  induction ys with
  | nil => simp [pairs,mass]
  | cons y ys ih =>
    rw [show pairs (y::ys) xs = xs.map (Prod.mk y) ++ pairs ys xs by rfl,
      addMass,oneFallback,ih,List.length_cons,Nat.succ_mul]
    by_cases he : E y <;> simp [mass,he,Nat.succ_mul] <;> omega

theorem realMarginal (xs : List W) (ok : W → Bool) (E : W → Prop) :
    mass (pairs (xs.filter ok) xs) (fun p => E (chooseReal ok p)) =
    xs.length * mass (xs.filter ok) E := by
  rw [realCount,Nat.mul_comm (mass _ E),← Nat.add_mul]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : ok x <;> simp [h] <;> omega
end
end Audit.Finite
