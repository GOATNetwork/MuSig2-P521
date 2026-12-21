import WeightLocal

namespace Audit.Finite.Selection.Model
open Audit.Concrete Adaptive
variable {A W C : Type} {g : Games A W} {a : A} (p : Model g a C)

theorem localLaw : p.LocalLaw := by
  intro c t k q v st i draw
  simp only [p.simulation,execute]
  let b := p.base c
  cases draw with
  | digest =>
    let key := names i.arg.ps
    have eq : (fun j => put t (.digest key) v (.digest j)) =
        put (withOracles b t).digest key v := by funext j; simp [put,withOracles]
    have ch : withOracles b (put t (.digest key) v) =
        {withOracles b t with digest := put (withOracles b t).digest key v} := by
      unfold withOracles; rw [eq]; rfl
    change Local _ _ _ _ (withOracles b (put t (.digest key) v))
    rw [ch]; exact digestLocal _ _ _
  | binding key _ =>
    have eq : (fun j => put t (.binding key) v (.binding j)) =
        put (withOracles b t).binding key v := by funext j; simp [put,withOracles]
    have ch : withOracles b (put t (.binding key) v) =
        {withOracles b t with binding := put (withOracles b t).binding key v} := by
      unfold withOracles; rw [eq]; rfl
    rw [ch]; exact bindingLocal _ _ _
  | challenge key =>
    have eq : (fun j => put t (.challenge key) v (.challenge j)) =
        put (withOracles b t).challenge key v := by funext j; simp [put,withOracles]
    have ch : withOracles b (put t (.challenge key) v) =
        {withOracles b t with challenge := put (withOracles b t).challenge key v} := by
      unfold withOracles; rw [eq]; rfl
    rw [ch]; exact challengeLocal _ _ _
  | roster P _ _ _ _ _ =>
    let d := (g.run a (p.source.embed c t)).tape.digest (names i.arg.ps)
    have ww : (fun x y => put t (.weight d P.x) v (.weight x y)) =
        (fun x y => if x = d ∧ y = P.x then v else t (.weight x y)) := by
      funext x y; simp [put]
    have ch : withOracles b (put t (.weight d P.x) v) = reweight (withOracles b t) d P.x v := by
      simp only [withOracles,reweight]; rw [ww]; rfl
    rw [ch]; exact weightLocal _ _ _ _

theorem chronology (nd : p.Distinct) : p.Chronology :=
  p.chronologyOfLocal nd p.localLaw

theorem conditionalOfDistinct (nd : p.Distinct) (c : C) (k : Kind) (i : Nat)
    (q : Address) (mem : q ∈ p.source.keys) (rhs v : Nat) (hv : v < alphabet q) :
    let ts := tables p.source.width p.source.keys
    mass ts (fun f => p.charged c k i q rhs f ∧ f q = v) * alphabet q =
      mass ts (p.charged c k i q rhs) :=
  p.conditional (p.chronology nd) c k i q mem rhs v hv

#print axioms chronology
#print axioms conditionalOfDistinct
end Audit.Finite.Selection.Model
