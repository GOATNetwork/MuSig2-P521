import Probability
namespace Audit.Finite
open Audit.Concrete Audit.Exact
noncomputable section
variable {A W : Type} {u : Budget}

-- A certificate for the two scans, before packing the solver output.
def Extracts (x : Path u) : Prop :=
  let s := replay x
  let r := s.count.x.delivered+1
  let f := scan x.tape r s.db.F u.d
  let g := scan x.tape u.d (complete u x.tape s f.missing) u.d
  f.h = r ∧ g.h = u.d ∧
    ∀ j < u.d, g.A (j+1) u.p = x.tape.log (x.tape.Y (j+1))

theorem extract (x : Path u) (win : (replay x).win = true) (h : Extracts x) :
    recovered x := by
  unfold Extracts at h
  dsimp only at h
  simp only [recovered,outcome,terminalRun,win,if_true,h.1,h.2.1,Option.some.injEq]
  exact List.map_congr_left (fun j hj => h.2.2 j (List.mem_range.mp hj))

-- The adversary coins and oracle tables must already be coupled.
theorem replayEq (x : Path u) (h : identity x = false) :
    replay x = process x.tape x.input := by simp [replay,selected,h]

structure Games (A W : Type) where
  budget : Budget
  n : Nat
  positive : 0 < n
  span : 2^528 ≤ 129*n
  seed : W
  rest : List W
  time : A → Nat
  output : ∀ a, 1 ≤ time a
  run : A → W → Path budget
  order : ∀ a w, (run a w).tape.n = n
  within : ∀ a w, accepted (run a w)
  timed : ∀ a w, (run a w).time ≤ time a
  real : A → W → DriverState

namespace Games
variable (g : Games A W)
def xs := g.seed :: g.rest
def p : Params := ⟨g.n,g.positive,g.span,g.budget.s,g.budget.l,g.budget.h,g.budget.b,g.budget.c⟩
def win (a : A) (w : W) := (g.real a w).win = true
def charge := g.xs.length*g.p.delta
def family : Family A W Nat where
  budget := g.budget
  time := g.time
  output := g.output
  seed := g.seed
  run := g.run
  within := g.within
  timed := g.timed
  probability := fun E => mass g.xs E * g.p.scale * 2
  realWin := g.win
  half := g.xs.length*g.p.scale
  shift := fun v => v - g.charge*2
  mono := fun _ _ h => Nat.sub_le_sub_right h _
  trans := fun _ _ _ => Nat.le_trans

-- Each challenger coordinate is individually uniform over the encoded
-- group, with the identity encoded as zero. No joint independence needed.
def draw (a : A) (j : Nat) (w : W) := (g.run a w).tape.Y (j+1)
structure Uniform (a : A) (j : Nat) where
  groups : List (List W)
  partition : groups.flatten.Perm g.xs
  uniform : ∀ b ∈ groups, (b.map (g.draw a j)).Perm (List.range g.n)

def identityTest (a : A) (j : Nat) (u : g.Uniform a j) : Test g.xs g.p.n g.p.n where
  event := fun w => g.draw a j w = 0
  blocks := u.groups.map fun b => ⟨b,g.draw a j,0⟩
  partition := by simpa [List.flatMap_def,Function.comp_def] using u.partition
  valid := by
    intro b hb
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
    exact ⟨u.uniform l hl,fun w _ e => by simp [e]⟩

def zeros (a : A) (u : ∀ j, j < g.budget.d → g.Uniform a j) :=
  (List.range g.budget.d).attach.map fun j =>
    g.identityTest a j.val (u j.val (List.mem_range.mp j.property))

theorem identityCovered (a : A) (u : ∀ j, j < g.budget.d → g.Uniform a j)
    (w : W) (h : identity (g.run a w) = true) : hit (g.zeros a u) w := by
  obtain ⟨j,hj,e⟩ := List.any_eq_true.mp h
  exact ⟨_,List.mem_map.mpr ⟨⟨j,hj⟩,List.mem_attach _ _,rfl⟩,by
    change (g.run a w).tape.Y (j+1) = 0
    exact eq_of_beq e⟩

-- These are protocol obligations. None is a probability inequality.
structure Evidence (a : A) where
  tests : Catalogue g.xs g.p
  draws : ∀ j, j < g.budget.d → g.Uniform a j
  coordinates : tests.zero = g.zeros a draws
  view : ∀ w ∈ g.xs, identity (g.run a w) = false →
    let x := g.run a w
    (g.real a w).answers = (process x.tape x.input).answers ∧
    (g.real a w).win = (process x.tape x.input).win
  scans : ∀ w ∈ g.xs, ¬ bad tests w → (replay (g.run a w)).win = true →
    Extracts (g.run a w)

theorem reduction (a : A) (e : g.Evidence a) :
    g.family.shift (g.family.probability (g.family.realWin a)) ≤
      g.family.probability (fun w => recovered (g.family.run a w)) := by
  have h := cover g.xs (g.win a) (fun w => recovered (g.run a w)) (bad e.tests) (by
    intro w hw hwins
    by_cases b : bad e.tests w
    · exact .inr b
    have i : identity (g.run a w) = false := by
      cases hi : identity (g.run a w) with
      | false => rfl
      | true => exact False.elim (b (.inl (.inl (.inl (.inl (e.coordinates.symm ▸ g.identityCovered a e.draws w hi))))))
    have v : (replay (g.run a w)).win = true := by
      rw [replayEq _ i,← (e.view w hw i).2]
      exact hwins
    exact .inl (extract _ v (e.scans w hw b v)))
  have t := Nat.mul_le_mul_right g.p.scale h
  rw [Nat.add_mul] at t
  have z := loss e.tests
  simp only [family,charge]
  omega

theorem corollary (T : Nat) (cert : ∀ a, g.Evidence a)
    (hard : ∀ a n, n < T → (∀ w, budgetedCost (g.run a w) ≤ n) →
      ¬ g.family.shift g.family.half ≤ g.family.probability (fun w => success (g.run a w))) :
    let game := familyGame g.family
    let U := max 1 (T - overhead g.budget)
    AtThreshold game U ∧
    (∀ k, 2^k + overhead g.budget ≤ T → AtThreshold game (2^k)) ∧
    ((¬ ∃ n, Qualifies game n) ∨
    ∃ t, Qualifies game t ∧ AtThreshold game t ∧ U ≤ t ∧ U.log2 ≤ t.log2) :=
  corollary1 g.family T (fun a => g.reduction a (cert a)) hard
#print axioms reduction
#print axioms corollary
end Games
end
end Audit.Finite
