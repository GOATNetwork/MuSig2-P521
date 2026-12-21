import Coupled
import Adaptive
namespace Audit.Finite
open Audit.Concrete
variable {u : Budget} {W : Type}

-- The actual counts include cache hits. Each fresh assignment costs at
-- most one call, and a nested challenge is charged on a binding miss.
structure Sizes where
  d : Nat
  w : Nat
  b : Nat
  c : Nat
  s : Nat

def sizes (x : Path u) : Sizes :=
  let e := (replay x).count
  ⟨e.x.lists,e.x.hw,e.x.binds,e.chals,u.s⟩

def limits (p : Params) : Sizes := ⟨p.D,p.hW,p.B,p.C,p.s⟩

inductive Kind where | digest | roster | binding | challenge

def slots (k : Kind) (z : Sizes) :=
  match k with
  | .digest => z.d*(z.d-1)/2 + z.d*z.w
  | .roster => z.d*(z.d+z.b+z.c+z.s+z.s*z.b+1)
  | .binding => z.b*(z.b+z.d*z.s+z.c*z.s)
  | .challenge => z.c*(z.s+z.s*z.b+1)

theorem slotsMono (k : Kind) {x y : Sizes} (d : x.d ≤ y.d) (w : x.w ≤ y.w)
    (b : x.b ≤ y.b) (c : x.c ≤ y.c) (s : x.s ≤ y.s) : slots k x ≤ slots k y := by
  have dd := Nat.mul_le_mul d (Nat.sub_le_sub_right d 1)
  have sb := Nat.mul_le_mul s b
  have ds := Nat.mul_le_mul d s
  have cs := Nat.mul_le_mul c s
  cases k <;> simp only [slots]
  · exact Nat.add_le_add (by omega) (Nat.mul_le_mul d w)
  · exact Nat.mul_le_mul d (by omega)
  · exact Nat.mul_le_mul b (by omega)
  · exact Nat.mul_le_mul c (by omega)

variable {A : Type}
theorem capacity (g : Games A W) (a : A) (w : W) (k : Kind) :
    slots k (sizes (g.run a w)) ≤ slots k (limits g.p) := by
  have m := metered (g.run a w).tape (selected (g.run a w))
  have fit := g.within a w
  have v : Audit.Valid g.budget (replay (g.run a w)).count :=
    ⟨m.reach.tr,fit,m.reach.keys,m.reach.nested⟩
  obtain ⟨_,_,d,b,c,_⟩ := roots v
  exact slotsMono k d fit.2.2.2.1 b c (Nat.le_refl _)

-- A failure index may be inactive. A live index compares one raw draw
-- modulo n with a target. Its block fixes the target before the draw.
structure Comparison where
  raw : Nat
  target : Nat
  address : Adaptive.Address

def matchesAt (n : Nat) (xs : List Comparison) (i : Nat) :=
  ∃ z, xs[i]? = some z ∧ z.raw % n = z.target

structure Layout (g : Games A W) (k : Kind) (m : Nat) (log : W → List Comparison) where
  blocks : Nat → List (Block W)
  partition : ∀ i < slots k (limits g.p), ((blocks i).flatMap Block.rows).Perm g.xs
  uniform : ∀ i < slots k (limits g.p), ∀ b ∈ blocks i,
    (b.rows.map b.raw).Perm (List.range m)
  fixed : ∀ i < slots k (limits g.p), ∀ b ∈ blocks i, ∀ w ∈ b.rows,
    ∀ z, (log w)[i]? = some z → z.raw = b.raw w ∧ z.target = b.target

structure Checks (g : Games A W) (a : A) (k : Kind) (m : Nat) where
  log : W → List Comparison
  fits : ∀ w, (log w).length ≤ slots k (sizes (g.run a w))
  layout : Layout g k m log

namespace Checks
variable {g : Games A W} {a : A} {k : Kind} {m : Nat} (c : Checks g a k m)
def tests (n : Nat) : List (Test g.xs m n) :=
  List.ofFn fun i : Fin (slots k (limits g.p)) =>
    ⟨fun w => matchesAt n (c.log w) i.val,c.layout.blocks i.val,c.layout.partition _ i.isLt,by
      intro b hb
      refine ⟨c.layout.uniform _ i.isLt b hb,?_⟩
      rintro w hw ⟨z,hz,e⟩
      obtain ⟨r,t⟩ := c.layout.fixed _ i.isLt b hb w hw z hz
      rwa [← r,← t]⟩

theorem length (n : Nat) : (c.tests n).length = slots k (limits g.p) := List.length_ofFn

theorem cover (n : Nat) (w : W) (i : Nat) (h : matchesAt n (c.log w) i) :
    hit (c.tests n) w := by
  have small : i < (c.log w).length := by
    obtain ⟨z,hz,_⟩ := h
    exact List.getElem?_eq_some_iff.mp hz |>.choose
  have hi := Nat.lt_of_lt_of_le small (Nat.le_trans (c.fits w) (capacity g a w k))
  exact ⟨_,List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩,h⟩
end Checks
end Audit.Finite
