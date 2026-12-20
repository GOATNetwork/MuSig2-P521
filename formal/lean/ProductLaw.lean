import Coupled
namespace Audit.Finite
open Audit.Concrete

-- Cartesian powers retain multiplicities, including those from coins.
def vectors (alphabet : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => alphabet.flatMap (fun x => (vectors alphabet d).map (List.cons x))

def nonzero (x : Nat) := !(x == 0)

theorem restricted (xs : List Nat) (d : Nat) :
    (vectors xs d).filter (fun v => v.all nonzero) = vectors (xs.filter nonzero) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [vectors,vectors,List.filter_flatMap,← ih]
    generalize vectors xs d = ys
    clear ih
    have z : ys.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    induction xs with
    | nil => rfl
    | cons x xs step =>
      cases hx : nonzero x <;>
        simp [List.filter_map,Function.comp_def,hx,z] at step ⊢ <;> exact step

variable {C : Type}
def inputs (coins : List C) (xs : List Nat) (d : Nat) :=
  coins.flatMap fun c => (vectors xs d).map (Prod.mk c)

theorem restrictedInputs (coins : List C) (xs : List Nat) (d : Nat) :
    (inputs coins xs d).filter (fun p => p.2.all nonzero) =
    inputs coins (xs.filter nonzero) d := by
  simp only [inputs,List.filter_flatMap,List.filter_map,Function.comp_def,restricted]

namespace Source
variable {A W : Type} (s : Source A W)
def observableInput (coin : W → C) (w : W) :=
  (coin w,(List.range s.u.d).map (fun j => (s.tape w).Y (j+1)))

theorem goodInputs (coin : W → C) (coins : List C)
    (product : (s.base.map (s.observableInput coin)).Perm
      (inputs coins (List.range s.n) s.u.d)) :
    (s.good.map (s.observableInput coin)).Perm
      (inputs coins ((List.range s.n).filter nonzero) s.u.d) := by
  rw [← restrictedInputs]
  have pp := product.filter (fun p => p.2.all nonzero)
  rw [List.filter_map] at pp
  simpa [good,observableInput,Function.comp_def,ok,nonzero,List.all_map,
    List.all_eq_not_any_not] using pp
end Source
end Audit.Finite

namespace Audit.Finite.Source
open Audit.Concrete
open scoped Classical
variable {A W C : Type} (s : Source A W)

-- The projection must retain every coin used by the real transcript.
-- A witness for evaluate fixes how those inputs drive the real signer.
theorem realProduct (l : s.Law) (a : A) (coin : W → C) (coins : List C)
    (product : (s.base.map (s.observableInput coin)).Perm
      (inputs coins (List.range s.n) s.u.d))
    (evaluate : C × List Nat → DriverState)
    (factor : ∀ w ∈ s.good, (s.trial a w).real = evaluate (s.observableInput coin w))
    (E : DriverState → Prop) :
    mass (s.game l).xs (fun p => E ((s.game l).real a p)) =
      s.base.length * mass (inputs coins ((List.range s.n).filter nonzero) s.u.d)
        (fun p => E (evaluate p)) := by
  rw [s.support l]
  refine Eq.trans (realMarginal s.base s.ok (fun w => E (s.trial a w).real)) ?_
  have h := (s.goodInputs coin coins product).filter (fun p => decide (E (evaluate p)))
  unfold mass
  rw [← h.length_eq,List.filter_map,List.length_map]
  congr 2
  apply List.filter_congr
  intro w hw
  simp only [Function.comp_apply,factor w hw]

#print axioms realProduct
end Audit.Finite.Source
