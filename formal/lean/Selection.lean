import Provenance
import AdaptiveLayout
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive Provenance
variable {u : Budget} {A W C : Type}

-- Follow both logs up to the last comparison charged to q. Other tests
-- in the same transaction can have different raw words and targets.
inductive Sync (q : Address) : List Comparison → List Comparison → Prop where
  | stop {xs ys} : (∀ z ∈ xs, z.address ≠ q) → Sync q xs ys
  | step {x y xs ys} : (x.address = q → y.address = q ∧ y.target = x.target) →
      Sync q xs ys → Sync q (x::xs) (y::ys)

theorem locate {xs ys q} (h : Sync q xs ys) (i : Nat) (z : Comparison)
    (hz : xs[i]? = some z) (eq : z.address = q) :
    ∃ y, ys[i]? = some y ∧ y.address = q ∧ y.target = z.target := by
  induction h generalizing i with
  | stop no => exact False.elim (no z (List.mem_iff_getElem?.mpr ⟨i,hz⟩) eq)
  | step a _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hz
      subst z
      exact ⟨_,rfl,a eq⟩
    | succ i => exact ih i hz

-- The unused product cell has no port in Tape. Changing it cannot
-- affect the input policy, actual requests or any of the four logs.
theorem reserve (t : Tape) (f : Table Address) (m v : Nat) :
    withOracles t (put f (.reserve m) v) = withOracles t f := by
  simp [withOracles,put]

def execute (t : Tape) (ask : Audit.Finite.Policy u) (fuel time : Nat) : Path u :=
  ⟨t,(play t (oracleShare t) ask fuel {}).1,time⟩

structure Model (g : Games A W) (a : A) (C : Type) where
  source : Adaptive.Product Address C W
  alphabetOK : source.width = alphabet
  law : (source.worlds source.coins).Perm g.xs
  base : C → Tape
  policy : C → Audit.Finite.Policy g.budget
  fuel : Nat
  simulation : ∀ c t, g.run a (source.embed c t) =
    execute (withOracles (base c) t) (policy c) fuel (g.time a)
  support : ∀ c, ∀ t ∈ tables source.width source.keys, ∀ k,
    ∀ z ∈ Provenance.rows k (g.run a (source.embed c t)), z.address ∈ source.keys
  unused : ∀ k, Address.reserve (width k) ∈ source.keys

namespace Model
variable {g : Games A W} {a : A} (p : Model g a C)
def journal (c : C) (k : Kind) (t : Table Address) :=
  Provenance.rows k (g.run a (p.source.embed c t))

theorem inactive (c : C) (k : Kind) (t : Table Address) (v : Nat) :
    p.journal c k (put t (.reserve (width k)) v) = p.journal c k t := by
  simp only [journal,p.simulation,reserve]

theorem correct (c : C) (k : Kind) (t : Table Address)
    (z : Comparison) (hz : z ∈ p.journal c k t) :
    z.raw = t z.address ∧ p.source.width z.address = width k := by
  have h := allRows k (g.run a (p.source.embed c t)) z hz
  rw [p.simulation] at h
  rw [p.alphabetOK]
  refine ⟨h.1.trans ?_,h.2.1⟩
  cases e : z.address with
  | reserve n => exact False.elim (h.2.2 n e)
  | _ => rfl

def key (c : C) (k : Kind) (i : Nat) (t : Table Address) :=
  ((p.journal c k t)[i]?.map Comparison.address).getD (.reserve (width k))
def rhs (c : C) (k : Kind) (i : Nat) (t : Table Address) :=
  ((p.journal c k t)[i]?.map Comparison.target).getD 0

def Consistent := ∀ c k t q v, Sync q (p.journal c k t) (p.journal c k (put t q v))

def rule (h : p.Consistent) (c : C) (k : Kind) (i : Nat) :
    Rule p.source.width p.source.keys (width k) where
  key := p.key c k i
  rhs := p.rhs c k i
  mem := by
    intro t ht
    unfold key
    cases e : (p.journal c k t)[i]? with
    | none => exact p.unused k
    | some z => exact p.support c t ht k z (List.mem_iff_getElem?.mpr ⟨i,e⟩)
  size := by
    intro t
    unfold key
    cases e : (p.journal c k t)[i]? with
    | none => rw [p.alphabetOK]; rfl
    | some z => exact (p.correct c k t z (List.mem_iff_getElem?.mpr ⟨i,e⟩)).2
  fixed := by
    intro t v
    cases e : (p.journal c k t)[i]? with
    | none => simp [key,rhs,e,p.inactive]
    | some z =>
      obtain ⟨y,hy,addr,target⟩ := locate (h c k t z.address v) i z e rfl
      simp [key,rhs,e,hy,addr,target]

def index (h : p.Consistent) (k : Kind) (i : Nat) :
    p.source.Index (width k) (fun w => Provenance.rows k (g.run a w)) i where
  choose := fun c => p.rule h c k i
  spec := by
    intro c t z e
    change (p.journal c k t)[i]? = some z at e
    have a := p.correct c k t z (List.mem_iff_getElem?.mpr ⟨i,e⟩)
    simp [rule,key,rhs,e,a.1]

noncomputable def layout (h : p.Consistent) (k : Kind) :
    Layout g k (width k) (fun w => Provenance.rows k (g.run a w)) :=
  p.source.layout p.law (fun i _ => p.index h k i)
#print axioms layout
end Model
end Audit.Finite.Selection
