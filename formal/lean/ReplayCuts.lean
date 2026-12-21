import LocalCuts
import WeightCut
import PolicyPrefix
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive
variable {u : Budget}

-- Facts about the original request only. The other answer, including
-- the final win bit, need not agree.
inductive Draw (t : Tape) (st : DriverState) (i : Input u) : Kind → Address → Prop where
  | digest : Draw t st i .digest (.digest (names i.arg.ps))
  | binding (key : BKey) (miss : (answer t st i).nested = true) :
      Draw t st i .binding (.binding key)
  | challenge (key : CKey) : Draw t st i .challenge (.challenge key)
  | roster (p : Point) (j : Nat) (mem : (p,j) ∈ i.arg.ps.zipIdx) (random : j ≠ 1)
      (distinct : (names i.arg.ps).Nodup)
      (miss : RosterLog.fresh t st i (answer t st i)) :
      Draw t st i .roster (.weight (t.digest (names i.arg.ps)) p.x)

theorem localFrozen (base : Tape) (t : Table Address) (q : Address) (v : Nat)
    (k : Kind) (st : DriverState) (i : Input u) (draw : Draw (withOracles base t) st i k q) :
    Frozen k q (withOracles base t) (withOracles base (put t q v)) st i := by
  cases draw with
  | digest => exact digestFrozen _ (fun key => put t _ v (.digest key)) _ _ _
  | binding key miss =>
    exact bindingFrozen _ (fun b => put t (.binding key) v (.binding b)) _ _ _ miss
  | challenge key =>
    exact ⟨fun c => put t (.challenge key) v (.challenge c),rfl⟩
  | roster p j mem random distinct miss =>
    let a := withOracles base t
    let d := a.digest (names i.arg.ps)
    have changed : withOracles base (put t (.weight d p.x) v) = reweight a d p.x v := by
      have ww : (fun x y => put t (.weight d p.x) v (.weight x y)) =
          (fun x y => if x = d ∧ y = p.x then v else t (.weight x y)) := by
        funext x y; simp [put]
      simp only [withOracles,reweight,a]
      rw [ww]
      rfl
    change Frozen _ _ a (withOracles base (put t (.weight d p.x) v)) _ _
    rw [changed]
    have l := listClassEq (reweight a d p.x v) a st i
    simp only [listClass,Prod.mk.injEq] at l
    have xy := coordinate a _ distinct p j v mem random
    refine ⟨miss,?_,rfl,rfl,rfl,rfl,j,v,xy⟩
    unfold RosterLog.fresh
    rw [l.2]
    exact miss

-- The chronological obligation concerns a pair of complete executions.
-- The same selected request must be reached with the same earlier state.
structure Reach (k : Kind) (q : Address) (x y : Path u) where
  xs : List (Input u)
  i : Input u
  left : ∃ ys, selected x = xs ++ i::ys
  safe : unchanged x.tape y.tape {} xs
  live : (process x.tape xs).count.x.out = 0
  history : prior k x.tape xs = prior k y.tape xs
  draw : Draw x.tape (process x.tape xs) i k q
  last : ∀ z ∈ (Provenance.rows k x).drop (afterRequest k x.tape xs i).length, z.address ≠ q

namespace Model
variable {A W C : Type} {g : Games A W} {a : A} (p : Model g a C)
def Chronology :=
  ∀ c k t q v, (∃ z ∈ p.journal c k t, z.address = q) →
    Nonempty (Reach k q (g.run a (p.source.embed c t))
      (g.run a (p.source.embed c (put t q v))))

theorem prefixLaw (chron : p.Chronology) : p.PrefixLaw := by
  intro c k t q v active
  obtain ⟨h⟩ := chron c k t q v active
  obtain ⟨ys,old⟩ := h.left
  have safe := h.safe
  have pair := reached (p.base c) t (put t q v) (p.policy c) p.fuel (g.time a) h.xs h.i ys
  rw [← p.simulation,← p.simulation] at pair
  obtain ⟨driver,right⟩ := pair old safe
  refine ⟨⟨h.xs,h.i,h.left,right,h.live,driver,h.history,?_,h.last⟩⟩
  have d := h.draw
  have tape (f : Table Address) :
      (g.run a (p.source.embed c f)).tape = withOracles (p.base c) f := by
    rw [p.simulation]; rfl
  simp only [tape] at d ⊢
  exact localFrozen _ _ _ _ _ _ _ d
#print axioms prefixLaw

def charged (c : C) (k : Kind) (i : Nat) (q : Address) (rhs : Nat) (t : Table Address) :=
  ∃ z, (p.journal c k t)[i]? = some z ∧ z.address = q ∧ z.target = rhs

theorem unchangedCharge (chron : p.Chronology) (c : C) (k : Kind) (i : Nat)
    (q : Address) (rhs : Nat) (t : Table Address) (v : Nat) :
    p.charged c k i q rhs (put t q v) ↔ p.charged c k i q rhs t := by
  have forward (f : Table Address) (a : Nat) (h : p.charged c k i q rhs f) :
      p.charged c k i q rhs (put f q a) := by
    obtain ⟨z,hz,eq,val⟩ := h
    obtain ⟨y,hy,addr,target⟩ := locate (p.consistent (p.prefixLaw chron) c k f q a) i z hz eq
    exact ⟨y,hy,addr,target.trans val⟩
  refine ⟨fun h => ?_, forward t v⟩
  have h' := forward _ (t q) h
  have restore : put (put t q v) q (t q) = t := by
    funext j
    by_cases e : j = q <;> simp [put,e]
  rwa [restore] at h'

-- Exact mass for an actual active comparison, with no artificial
-- answer on absent indices. Unreachable charges have zero mass.
theorem conditional (chron : p.Chronology) (c : C) (k : Kind) (i : Nat)
    (q : Address) (mem : q ∈ p.source.keys) (rhs v : Nat) (hv : v < alphabet q) :
    let ts := tables p.source.width p.source.keys
    mass ts (fun f => p.charged c k i q rhs f ∧ f q = v) * alphabet q =
      mass ts (p.charged c k i q rhs) := by
  have eq := balance p.source.width p.source.keys q mem (p.charged c k i q rhs)
    (p.unchangedCharge chron c k i q rhs) v (by rw [p.alphabetOK]; exact hv)
  rw [show p.source.width q = alphabet q by rw [p.alphabetOK]] at eq
  exact eq
#print axioms conditional
end Model
end Audit.Finite.Selection
