import Simulation
namespace Audit.Concrete
set_option maxHeartbeats 4000000

-- For each forger the solver is the reduction on the same set of tapes
-- and schedules. Its local work is the actual least uniform upper bound.
structure Experiment (A P : Type) [LE P] where
 budget : Budget
 time : A → Nat
 output : ∀ a, 1 ≤ time a
 possible : A → Path budget → Prop
 adv : A → P
 success : A → P
 half : P
 shift : P → P
 mono : ∀ x y, x ≤ y → shift x ≤ shift y
 trans : ∀ x y z : P, x ≤ y → y ≤ z → x ≤ z

variable {A P : Type} [LE P] (g : Experiment A P)
def IsBound (a : A) (n : Nat) : Prop :=
 ∀ x : Path g.budget, g.possible a x → accepted x → x.time ≤ g.time a →
 transcriptCost x ≤ n

theorem bounded (a : A) : IsBound g a (g.time a + overhead g.budget) := by
 intro x _ hx ht
 exact Nat.le_trans (lemma7_concrete x hx) (Nat.add_le_add_right ht _)

theorem existsWorst (a : A) :
 ∃ n, IsBound g a n ∧ ∀ m, IsBound g a m → n ≤ m :=
 least (IsBound g a) _ (bounded g a)
noncomputable def worstCost (a : A) := Classical.choose (existsWorst g a)
theorem worstSpec (a : A) :
 IsBound g a (worstCost g a) ∧ ∀ m, IsBound g a m → worstCost g a ≤ m :=
 Classical.choose_spec (existsWorst g a)
theorem solverWork (a : A) : worstCost g a ≤ g.time a + overhead g.budget :=
 (worstSpec g a).2 _ (bounded g a)

def Advantage := ∀ a, g.shift (g.adv a) ≤ g.success a
def Hardness (T : Nat) :=
 ∀ a, worstCost g a < T → ¬ g.shift g.half ≤ g.success a
noncomputable def derive (T : Nat) (h1 : Advantage g) (hA : Hardness g T) :
 Premise A A P where
 ta := g.time
 tb := worstCost g
 adv := g.adv
 success := g.success
 half := g.half
 cut := g.shift g.half
 T := T
 R := overhead g.budget
 output := g.output
 solver := id
 reduction := fun a ha => g.trans _ _ _ (g.mono _ _ ha) (h1 a)
 work := solverWork g
 hardness := hA

def Qualifies (n : Nat) := ∃ a, g.half ≤ g.adv a ∧ g.time a = n
def AtThreshold (n : Nat) := ∀ a, g.half ≤ g.adv a → n ≤ g.time a

theorem corollary1_concrete (T : Nat) (h1 : Advantage g) (hA : Hardness g T) :
 let U := max 1 (T - overhead g.budget)
 AtThreshold g U ∧
 (∀ k, 2^k + overhead g.budget ≤ T → AtThreshold g (2^k)) ∧
 ((¬ ∃ n, Qualifies g n) ∨
 ∃ t, Qualifies g t ∧ AtThreshold g t ∧ U ≤ t ∧ U.log2 ≤ t.log2) := by
 let f := derive g T h1 hA
 refine ⟨pointwise f, fun k hk => whole f k hk, ?_⟩
 by_cases h : ∃ n, Qualifies g n
 · obtain ⟨n,hn⟩ := h
   obtain ⟨t,hq,hm⟩ := least (Qualifies g) n hn
   obtain ⟨a,ha,he⟩ := hq
   have hi : IsInf f t :=
    ⟨fun x hx => hm (g.time x) ⟨x,hx,rfl⟩, fun _ hl => he ▸ hl a ha⟩
   exact Or.inr ⟨t,⟨a,ha,he⟩,hi.1,infimum f hi,bits f hi⟩
 · exact Or.inl h

#print axioms solverWork
#print axioms corollary1_concrete
end Audit.Concrete
