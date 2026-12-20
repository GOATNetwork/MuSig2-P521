import Std
namespace Audit.Coverage
-- One pair of addresses and one slot at a completed boundary.
structure Times where
  digest : Nat
  draw : Nat
  finish : Nat
  challenge : Nat
  induced : Nat
  address : Nat
  ordered : draw ≤ finish
  fresh : draw ≠ challenge
  atomicList : digest < draw ∨ finish < digest
  nested : draw < challenge → challenge ≤ finish → induced = address

-- Equality predicates stand for the three field equalities in Lemma 4.
-- The implications below describe the rejection guards on a clean trace.
structure Clean (t : Times) (dNZ uNZ xiZero thetaZero : Prop) : Prop where
  bindingThird : t.digest < t.challenge → t.challenge < t.draw → dNZ → ¬ xiZero
  bindingSecond : t.digest < t.draw → uNZ → ¬ thetaZero
  line11 : t.finish < t.challenge → t.digest < t.challenge → ¬ thetaZero → ¬ xiZero

theorem coverage {t : Times} {dNZ uNZ xiZero thetaZero : Prop}
    (clean : Clean t dNZ uNZ xiZero thetaZero)
    (known : t.digest < t.challenge) (other : t.induced ≠ t.address)
    (d : dNZ) (xi : xiZero) :
    t.finish < t.challenge ∧ thetaZero ∧ (uNZ → t.finish < t.digest) := by
  have before : t.draw < t.challenge := by
    have a := t.fresh
    have b : ¬ t.challenge < t.draw := fun h => clean.bindingThird known h d xi
    omega
  have done : t.finish < t.challenge := by
    have a : ¬ t.challenge ≤ t.finish := fun h => other (t.nested before h)
    omega
  have slope : thetaZero := Classical.byContradiction
    (fun h => clean.line11 done known h xi)
  refine ⟨done,slope,fun u => ?_⟩
  exact t.atomicList.resolve_left (fun h => clean.bindingSecond h u slope)

variable {R F : Type}
-- The distinguishing nonzero coordinate is chosen from the frozen roster
-- (K) or from the first nonce representation (J).
structure Lookup (R F : Type) where
  records : List R
  qualifies : R → Bool
  residue : R → F
  coordinate : F → F
  target : F
  cancel : ∀ x y, coordinate x = coordinate y → x = y
  unique : ∀ x ∈ records, ∀ y ∈ records, residue x = residue y → x = y
  agrees : ∀ x ∈ records, qualifies x → coordinate (residue x) = target

theorem selected (l : Lookup R F) (r : R) (hr : r ∈ l.records) (qr : l.qualifies r) :
    l.records.find? l.qualifies = some r := by
  cases h : l.records.find? l.qualifies with
  | none => exact False.elim (List.find?_eq_none.mp h r hr qr)
  | some x =>
    have hx := List.mem_of_find?_eq_some h
    have eq := (l.agrees x hx (List.find?_some h)).trans (l.agrees r hr qr).symm
    rw [l.unique x hx r hr (l.cancel _ _ eq)]

theorem stable (early late : Lookup R F) (r : R)
    (he : r ∈ early.records) (qe : early.qualifies r)
    (hl : r ∈ late.records) (ql : late.qualifies r) :
    early.records.find? early.qualifies = late.records.find? late.qualifies := by
  rw [selected early r he qe,selected late r hl ql]

-- Affine evaluation at a fixed challenge. Only the additive laws needed
-- for elimination are exposed. A pair represents constant and slope.
structure Linear (F : Type) where
  zero : F
  add : F → F → F
  eval : F → F
  zeroAdd : add zero zero = zero
  zeroEval : eval zero = zero
  distribute : ∀ a b, eval (add a b) = add (eval a) (eval b)
  interchange : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)

namespace Linear
variable (l : Linear F)
def sum (xs : List (F × F)) (f : F × F → F) :=
  xs.foldr (fun x s => l.add (f x) s) l.zero

theorem expand (xs : List (F × F)) (a b : F) :
    l.add (l.add a (l.eval b)) (l.sum xs (fun x => l.add x.1 (l.eval x.2))) =
    l.add (l.add a (l.sum xs Prod.fst)) (l.eval (l.add b (l.sum xs Prod.snd))) := by
  have aux : l.sum xs (fun y => l.add y.1 (l.eval y.2)) =
      l.add (l.sum xs Prod.fst) (l.eval (l.sum xs Prod.snd)) := by
    induction xs with
    | nil => simp [sum,l.zeroEval,l.zeroAdd]
    | cons y ys i =>
      unfold sum at *
      simp only [List.foldr_cons,i,l.distribute]
      exact l.interchange _ _ _ _
  rw [aux,l.distribute,l.interchange]

theorem independent (rows : List (F × F)) (beta A : F)
    (slope : l.add A (l.sum rows Prod.snd) ≠ l.zero)
    (line28 : l.add A (l.sum rows Prod.snd) ≠ l.zero →
      l.add (l.add beta (l.sum rows Prod.fst))
        (l.eval (l.add A (l.sum rows Prod.snd))) ≠ l.zero) :
    l.add (l.add beta (l.eval A))
      (l.sum rows (fun x => l.add x.1 (l.eval x.2))) ≠ l.zero := by
  rw [l.expand]
  exact line28 slope
end Linear
#print axioms coverage
#print axioms stable
#print axioms Linear.independent
end Audit.Coverage
