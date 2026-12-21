import ScanGap
namespace Audit.Finite.Rows
open Audit.Concrete
set_option maxHeartbeats 2000000

-- A test vanishes on all remaining rows except one. Only closure under
-- scaling and invariance under adding a vanishing vector are needed.
structure Test (n d : Nat) where
  van : Vec → Prop
  zero : ∀ a, (∀ j, 0 < j → j ≤ d → a j = 0) → van a
  mul : ∀ a m, van a → van (fun j => a j*m%n)
  add : ∀ a b c, (∀ j, (a j+b j)%n = c j%n) → van b → (van a ↔ van c)

def Separate (n d r h : Nat) (A : Matrix) :=
  ∀ i, h < i → i ≤ r → ∃ L : Test n d,
    ∀ a, h < a → a ≤ r → (L.van (A a) ↔ a ≠ i)

theorem exchanged {n d r h i : Nat} {A : Matrix}
    (sep : Separate n d r h A) (lo : h < i) (hi : i ≤ r) :
    Separate n d r h (swapRows A i (h+1)) := by
  let σ := fun x : Nat => if x = h+1 then i else if x = i then h+1 else x
  have perm (x) : σ (σ x) = x := by
    unfold σ; repeat' split
    all_goals omega
  have eq (x) : swapRows A i (h+1) x = A (σ x) := by
    unfold swapRows put σ
    split <;> try split
    all_goals rfl
  have range (x) (p : h < x) (l : x ≤ r) : h < σ x ∧ σ x ≤ r := by
    unfold σ; split <;> try split
    all_goals omega
  intro x px lx
  obtain ⟨L,w⟩ := sep (σ x) (range x px lx).1 (range x px lx).2
  refine ⟨L,?_⟩
  intro y py ly
  rw [eq,w _ (range y py ly).1 (range y py ly).2]
  exact not_congr ⟨fun e => by simpa only [perm] using congrArg σ e,congrArg σ⟩

theorem cleared {t : Tape} {d r h j : Nat} {B : Matrix}
    (pos : 0 < t.n) (sep : Separate t.n d r h B) :
    Separate t.n d r (h+1) (clear t B (h+1) j) := by
  intro i pi li
  obtain ⟨L,w⟩ := sep i (by omega) li
  let p := h+1
  let N := fun c => B p c * t.inv (B p j) % t.n
  have z : L.van N := L.mul _ _ ((w p (by unfold p; omega) (by unfold p; omega)).mpr
    (by unfold p; omega))
  refine ⟨L,?_⟩
  intro a pa la
  let b := fun c => N c * B a j % t.n
  have e (c) : (clear t B p j a c + b c)%t.n = B a c%t.n := by
    have lt : b c < t.n := Nat.mod_lt _ pos
    have ne : a ≠ p := by unfold p; omega
    simp only [clear,if_neg ne]
    rw [Nat.mul_comm (B a j)]
    change ((B a c+t.n-b c)%t.n + b c)%t.n = _
    rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right]
  exact (L.add _ b _ e (L.mul N _ z)).trans (w a (by omega) la)

theorem active {t : Tape} {d r : Nat} {A : Matrix} (pos : 0 < t.n)
    (sep : Separate t.n d r 0 A) (k : Nat) :
    (scan t r A k).h ≤ r ∧ Separate t.n d r (scan t r A k).h (scan t r A k).A := by
  induction k with
  | zero => exact ⟨Nat.zero_le _,sep⟩
  | succ k ih =>
    rw [nextScan]; unfold column; dsimp only
    split
    · exact ih
    · rename_i i hit
      obtain ⟨x,hx,ex⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
      have := List.mem_range.mp hx
      exact ⟨show (scan t r A k).h+1 ≤ r by omega,
        cleared (j := k+1) pos (exchanged ih.2 (i := i) (by omega) (by omega))⟩

theorem firstOfSeparate {t : Tape} {d r : Nat} {A : Matrix} (ar : Arithmetic t)
    (can : Canon t d r A) (sep : Separate t.n d r 0 A) : (scan t r A d).h = r := by
  obtain ⟨bound,final⟩ := active (Nat.lt_trans Nat.zero_lt_one ar.one) sep d (t := t)
  apply Classical.byContradiction; intro ne
  have lt : (scan t r A d).h < r := by omega
  obtain ⟨L,w⟩ := final r lt (by omega)
  have z := (invariant ar can d (by omega)).zeros r lt (by omega)
  exact (w r lt (by omega)).mp (L.zero _ z) rfl
end Audit.Finite.Rows
