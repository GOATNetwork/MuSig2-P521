import Views
namespace Audit.Finite
open Audit.Concrete
variable {A W : Type}

structure Source (A W : Type) where
  u : Budget
  n : Nat
  positive : 0 < n
  span : 2^528 ≤ 129*n
  seed : W
  rest : List W
  tape : W → Tape
  order : ∀ w, (tape w).n = n
  secret : ∀ w, Secrets (tape w)
  policy : A → W → Policy u
  time : A → Nat
  output : ∀ a, 1 ≤ time a
  fuel : A → Nat

namespace Source
variable (s : Source A W)
def trial (a : A) (w : W) : Trial s.u :=
  ⟨s.tape w,s.secret w,s.policy a w,s.fuel a,s.time a⟩
def base := s.seed :: s.rest
def ok (w : W) := !((List.range s.u.d).any (fun i => (s.tape w).Y (i+1) == 0))
def good := s.base.filter s.ok

structure Law where
  first : s.ok s.seed = true
  within : ∀ a w, accepted (s.trial a w).path
  blocks : Nat → List (List W)
  partition : ∀ j < s.u.d, (blocks j).flatten.Perm s.base
  uniform : ∀ j < s.u.d, ∀ b ∈ blocks j,
    (b.map (fun w => (s.tape w).Y (j+1))).Perm (List.range s.n)

variable (l : s.Law)
def game (l : s.Law) : Games A (W × W) where
  budget := s.u
  n := s.n
  positive := s.positive
  span := s.span
  seed := (s.seed,s.seed)
  rest := (pairs s.good s.base).tail
  time := s.time
  output := s.output
  run := fun a p => (s.trial a p.2).path
  order := fun _ p => s.order p.2
  within := fun a p => l.within a p.2
  timed := fun _ _ => Nat.le_refl _
  real := fun a p => (s.trial a (chooseReal s.ok p)).real

theorem support (l : s.Law) : (s.game l).xs = pairs s.good s.base := by
  simp [Games.xs,game,good,base,pairs,l.first]

theorem marginal (l : s.Law) (a : A) (E : DriverState → Prop) :
    mass (s.game l).xs (fun p => E ((s.game l).real a p)) =
    s.base.length * mass s.good (fun w => E (replay (s.trial a w).path)) := by
  rw [s.support l]
  refine Eq.trans (realMarginal s.base s.ok (fun w => E (s.trial a w).real)) ?_
  unfold mass
  congr 2
  apply List.filter_congr
  intro w hw
  have h := (List.mem_filter.mp hw).2
  have i : identity (s.trial a w).path = false := by
    change (!identity (s.trial a w).path) = true at h
    simpa using h
  dsimp only
  rw [Trial.fullView _ i]

def liftBlocks (ys : List W) (bs : List (List W)) :=
  ys.flatMap (fun y => bs.map (List.map (Prod.mk y)))

theorem partitionLift (ys : List W) (bs : List (List W)) (h : bs.flatten.Perm s.base) :
    (liftBlocks ys bs).flatten.Perm (pairs ys s.base) := by
  induction ys with
  | nil => exact .nil
  | cons y ys ih =>
    have t := h.map (Prod.mk y)
    rw [List.map_flatten] at t
    simp only [liftBlocks,pairs,List.flatMap_cons,List.flatten_append]
    exact t.append ih

def draws (l : s.Law) (a : A) (j : Nat) (hj : j < (s.game l).budget.d) :
    (s.game l).Uniform a j where
  groups := liftBlocks s.good (l.blocks j)
  partition := by rw [s.support l]; exact s.partitionLift _ _ (l.partition j hj)
  uniform := by
    intro b hb
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hb
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hy
    rw [List.map_map]
    exact l.uniform j hj xs hxs

theorem view (l : s.Law) (a : A) (p : W × W)
    (h : identity ((s.game l).run a p) = false) :
    (s.game l).real a p = process ((s.game l).run a p).tape ((s.game l).run a p).input := by
  have ok : s.ok p.2 = true := by
    change (!identity ((s.game l).run a p)) = true
    rw [h]; rfl
  change (s.trial a (chooseReal s.ok p)).real = _
  rw [chooseReal,if_pos ok]
  exact (s.trial a p.2).same
end Source
end Audit.Finite
