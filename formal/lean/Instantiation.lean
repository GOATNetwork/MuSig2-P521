import Transfer
namespace Audit.Concrete

-- The solver and its work are evaluated on the same complete executions.
-- World is an arbitrary sample space, not restricted to a finite support.
structure Family (A World P : Type) [LE P] where
 budget : Budget
 time : A → Nat
 output : ∀ a, 1 ≤ time a
 seed : World
 run : A → World → Path budget
 within : ∀ a w, accepted (run a w)
 timed : ∀ a w, (run a w).time ≤ time a
 probability : (World → Prop) → P
 realWin : A → World → Prop
 half : P
 shift : P → P
 mono : ∀ x y, x ≤ y → shift x ≤ shift y
 trans : ∀ x y z : P, x ≤ y → y ≤ z → x ≤ z

def recovered {u} (x : Path u) : Prop :=
 (outcome x).result = some ((List.range u.d).map (fun j => x.tape.log (x.tape.Y (j+1))))

variable {A World P : Type} [LE P] (f : Family A World P)
def familyGame : Experiment A P where
 budget := f.budget
 time := f.time
 output := f.output
 possible := fun a x => ∃ w, f.run a w = x
 adv := fun a => f.probability (f.realWin a)
 success := fun a => f.probability (fun w => recovered (f.run a w))
 half := f.half
 shift := f.shift
 mono := f.mono
 trans := f.trans

theorem familyWorst (a : A) (n : Nat) :
 worstCost (familyGame f) a ≤ n ↔ ∀ w, transcriptCost (f.run a w) ≤ n := by
 constructor
 · intro h w
   have h0 := (worstSpec (familyGame f) a).1 (f.run a w) ⟨w,rfl⟩
     (f.within a w) (f.timed a w)
   exact Nat.le_trans h0 h
 · intro h
   apply (worstSpec (familyGame f) a).2
   intro x hx _ _
   obtain ⟨w,he⟩ := hx
   exact he ▸ h w

-- A single uniform strict upper bound suffices on the whole sample space.
-- No cost-refinement, oracle-work or supplied maximal-cost witness is used.
theorem corollary1_family (T : Nat)
 (probabilityReduction : ∀ a, f.shift (f.probability (f.realWin a)) ≤
    f.probability (fun w => recovered (f.run a w)))
 (hard : ∀ a n, n < T → (∀ w, transcriptCost (f.run a w) ≤ n) →
    ¬ f.shift f.half ≤ f.probability (fun w => recovered (f.run a w))) :
 let g := familyGame f
 let U := max 1 (T - overhead f.budget)
 AtThreshold g U ∧
 (∀ k, 2^k + overhead f.budget ≤ T → AtThreshold g (2^k)) ∧
 ((¬ ∃ n, Qualifies g n) ∨
 ∃ t, Qualifies g t ∧ AtThreshold g t ∧ U ≤ t ∧ U.log2 ≤ t.log2) := by
 apply corollary1_concrete (familyGame f) T probabilityReduction
 intro a h
 exact hard a _ h ((familyWorst f a _).mp (Nat.le_refl _))

#print axioms familyWorst
#print axioms corollary1_family
end Audit.Concrete
