import Main
set_option maxRecDepth 12000
set_option exponentiation.threshold 600
namespace Audit.Finite
open Audit.Concrete Audit.Exact
open scoped Classical
noncomputable section
variable {W : Type}
def mass (xs : List W) (E : W → Prop) := (xs.filter (fun w => decide (E w))).length

theorem cover (xs : List W) (E F G : W → Prop)
    (h : ∀ w ∈ xs, E w → F w ∨ G w) :
    mass xs E ≤ mass xs F + mass xs G := by
  induction xs with
  | nil => simp [mass]
  | cons w ws ih =>
    specialize ih (fun x hx => h x (by simp [hx]))
    have hw := h w (by simp)
    unfold mass at *
    simp only [List.filter_cons]
    split <;> split <;> split <;> simp_all only [decide_eq_true_eq, List.length_cons] <;>
      first | omega | simp_all

structure Block (W : Type) where
  rows : List W
  raw : W → Nat
  target : Nat

-- Fix the other coins. Each raw word occurs exactly once in this block.
def Valid (m n : Nat) (E : W → Prop) (b : Block W) :=
  (b.rows.map b.raw).Perm (List.range m) ∧
  ∀ w ∈ b.rows, E w → b.raw w % n = b.target

theorem single (xs : List W) (raw : W → Nat) (nd : (xs.map raw).Nodup)
    (t : Nat) : mass xs (fun w => raw w = t) ≤ 1 := by
  induction xs with
  | nil => simp [mass]
  | cons w ws ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    by_cases e : raw w = t
    · have a : ∀ x ∈ ws, raw x ≠ t := fun x hx eq =>
        nd.1 (List.mem_map.mpr ⟨x,hx,eq.trans e.symm⟩)
      simp [mass,e,a]
      exact a
    · simpa [mass,e] using ih nd.2

theorem residues (xs : List W) (raw : W → Nat) (nd : (xs.map raw).Nodup)
    (n t k : Nat) :
    mass xs (fun w => raw w % n = t ∧ raw w / n < k) ≤ k := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    refine Nat.le_trans (cover xs _ (fun w => raw w % n = t ∧ raw w / n < k)
      (fun w => raw w = n*k+t) ?_) (Nat.add_le_add ih (single xs raw nd _))
    intro w _ h
    by_cases q : raw w / n < k
    · exact .inl ⟨h.1,q⟩
    · right
      have a := Nat.div_add_mod (raw w) n
      rw [show raw w / n = k by omega,h.1] at a
      exact a.symm

theorem blockBound {m n k : Nat} (hn : 0 < n) (hm : m ≤ k*n)
    (E : W → Prop) (b : Block W) (v : Valid m n E b) :
    mass b.rows E * m ≤ b.rows.length * k := by
  have nd := v.1.nodup_iff.mpr List.nodup_range
  have len : b.rows.length = m := by simpa using v.1.length_eq
  have h := cover b.rows E (fun w => b.raw w % n = b.target ∧ b.raw w / n < k)
    (fun _ => False) (by
      intro w hw he
      have a := List.mem_range.mp (v.1.mem_iff.mp (List.mem_map.mpr ⟨w,hw,rfl⟩))
      exact .inl ⟨v.2 w hw he,(Nat.div_lt_iff_lt_mul hn).mpr (Nat.lt_of_lt_of_le a hm)⟩)
  have z : mass b.rows (fun _ => False) = 0 := by simp [mass]
  rw [z,Nat.add_zero] at h
  rw [len,Nat.mul_comm m]
  exact Nat.mul_le_mul_right _ (Nat.le_trans h (residues _ _ nd _ _ _))

structure Test (xs : List W) (m n : Nat) where
  event : W → Prop
  blocks : List (Block W)
  partition : (blocks.flatMap Block.rows).Perm xs
  valid : ∀ b ∈ blocks, Valid m n event b

theorem testBound {xs : List W} {m n k : Nat} (hn : 0 < n) (hm : m ≤ k*n)
    (t : Test xs m n) : mass xs t.event * m ≤ xs.length * k := by
  unfold mass
  rw [← (t.partition.filter _).length_eq, ← t.partition.length_eq]
  have h := t.valid
  generalize t.blocks = bs at *
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have a := blockBound hn hm _ b (h b (by simp))
    specialize ih (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons,List.filter_append,List.length_append,Nat.add_mul]
    exact Nat.add_le_add a ih

def hit {xs : List W} {m n : Nat} (ts : List (Test xs m n)) (w : W) :=
  ∃ t ∈ ts, t.event w

theorem unionBound {xs : List W} {m n k : Nat} (hn : 0 < n) (hm : m ≤ k*n)
    (ts : List (Test xs m n)) :
    mass xs (hit ts) * m ≤ ts.length * (xs.length * k) := by
  induction ts with
  | nil =>
    have h : mass xs (hit ([] : List (Test xs m n))) = 0 := by
      unfold mass; rw [List.filter_eq_nil_iff.mpr (by simp [hit])]; rfl
    rw [h]; simp
  | cons t ts ih =>
    have h := cover xs (hit (t::ts)) (hit ts) t.event (by
      intro w _ hw
      simp only [hit,List.mem_cons] at *
      obtain ⟨x,hx,he⟩ := hw
      rcases hx with rfl | hx
      · exact .inr he
      · exact .inl ⟨x,hx,he⟩)
    rw [List.length_cons,Nat.succ_mul]
    apply Nat.le_trans (Nat.mul_le_mul_right m h)
    rw [Nat.add_mul]
    exact Nat.add_le_add ih (testBound hn hm t)

structure Params where
  n : Nat
  positive : 0 < n
  span : 2^528 ≤ 129*n
  s : Nat
  hL : Nat
  hW : Nat
  hB : Nat
  hC : Nat

namespace Params
variable (p : Params)
def D := p.hL+p.s+1
def B := p.hB+p.s
def C := p.hC+p.B+1
def digests := p.D*(p.D-1)/2+p.D*p.hW
def roster := p.D*(p.D+p.B+p.C+p.s+p.s*p.B+1)
def binding := p.B*(p.B+p.D*p.s+p.C*p.s)
def challenges := p.C*(p.s+p.s*p.B+1)
def scale := 2^528*p.n
def delta := (2*p.s+1)*2^528 + p.digests*(2^16*p.n) +
    p.roster*(129*p.n) + p.binding*(129*p.n) + p.challenges*(2^272*p.n)
end Params

structure Catalogue (xs : List W) (p : Params) where
  zero : List (Test xs p.n p.n)
  digest : List (Test xs (2^512) (2^512))
  roster : List (Test xs (2^528) p.n)
  bind : List (Test xs (2^528) p.n)
  challenge : List (Test xs (2^256) (2^256))
  nz : zero.length ≤ 2*p.s+1
  nd : digest.length ≤ p.digests
  nr : roster.length ≤ p.roster
  nb : bind.length ≤ p.binding
  nc : challenge.length ≤ p.challenges

variable {xs : List W} {p : Params}
def bad (c : Catalogue xs p) (w : W) :=
  (((hit c.zero w ∨ hit c.digest w) ∨ hit c.roster w) ∨ hit c.bind w) ∨ hit c.challenge w

theorem scaled {m n k r l : Nat} (hn : 0 < n) (hm : m ≤ k*n)
    {ts : List (Test xs m n)} (hl : ts.length ≤ l) (hr : p.scale = m*r) :
    mass xs (hit ts) * p.scale ≤ xs.length * (l*(k*r)) := by
  rw [hr,← Nat.mul_assoc]
  have a := Nat.le_trans (unionBound hn hm ts) (Nat.mul_le_mul_right _ hl)
  apply Nat.le_trans (Nat.mul_le_mul_right r a)
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.le_refl]

theorem join {E F : W → Prop} {x y : Nat}
    (a : mass xs E * p.scale ≤ xs.length*x)
    (b : mass xs F * p.scale ≤ xs.length*y) :
    mass xs (fun w => E w ∨ F w) * p.scale ≤ xs.length*(x+y) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (cover xs _ E F (fun _ _ h => h)))
  rw [Nat.add_mul,Nat.mul_add]
  exact Nat.add_le_add a b

theorem loss (c : Catalogue xs p) :
    mass xs (bad c) * p.scale ≤ xs.length*p.delta := by
  have a := scaled (p:=p) (k:=1) (r:=2^528) p.positive (by simp) c.nz
    (by unfold Params.scale; rw [Nat.mul_comm])
  have b := scaled (p:=p) (k:=1) (r:=2^16*p.n) (by exact Nat.pow_pos (by decide)) (by simp only [Nat.one_mul,Nat.le_refl]) c.nd
    (by unfold Params.scale; rw [← Nat.mul_assoc])
  have d := scaled (p:=p) (r:=p.n) p.positive p.span c.nr rfl
  have e := scaled (p:=p) (r:=p.n) p.positive p.span c.nb rfl
  have f := scaled (p:=p) (k:=1) (r:=2^272*p.n) (by exact Nat.pow_pos (by decide)) (by simp only [Nat.one_mul,Nat.le_refl]) c.nc
    (by unfold Params.scale; rw [← Nat.mul_assoc])
  simp only [Nat.one_mul] at a b f
  exact join (join (join (join a b) d) e) f
end
end Audit.Finite

namespace Audit.Finite
-- A frozen history determines a test before the fresh word is read.
-- The guard may disable the test. No conditioning on later acceptance.
structure Frozen (W H F : Type) (n : Nat) where
  history : W → H
  enabled : H → Prop
  lhs : H → Nat → F
  rhs : H → F
  injective : ∀ h, enabled h → ∀ i j, i < n → j < n → lhs h i = lhs h j → i = j

namespace Frozen
open scoped Classical
variable {W H F : Type} {n : Nat} (q : Frozen W H F n)
def fails (raw : W → Nat) (w : W) :=
  q.enabled (q.history w) ∧ q.lhs (q.history w) (raw w % n) = q.rhs (q.history w)

noncomputable def root (h : H) :=
  if e : ∃ i, i < n ∧ q.lhs h i = q.rhs h then Classical.choose e else 0

theorem valid {m : Nat} (hn : 0 < n) (rows : List W) (raw : W → Nat) (h : H)
    (fixed : ∀ w ∈ rows, q.history w = h)
    (uniform : (rows.map raw).Perm (List.range m)) :
    Valid m n (q.fails raw) ⟨rows,raw,q.root h⟩ := by
  refine ⟨uniform,?_⟩
  intro w hw e
  unfold fails at e
  rw [fixed w hw] at e
  have ex : ∃ i, i < n ∧ q.lhs h i = q.rhs h := ⟨_,Nat.mod_lt _ hn,e.2⟩
  simp only [root,dif_pos ex]
  exact q.injective h e.1 _ _ (Nat.mod_lt _ hn) (Classical.choose_spec ex).1
    (e.2.trans (Classical.choose_spec ex).2.symm)
end Frozen
end Audit.Finite
