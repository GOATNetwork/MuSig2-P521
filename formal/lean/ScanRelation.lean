import ScanRows
namespace Audit.Finite.Rows
open Audit.Concrete
set_option maxHeartbeats 2000000

-- An auxiliary evaluation vector witnesses a linear dependence of
-- column k+1 on columns 1 through k. Only the modulus is shared.
def Holds (v : Tape) (k r : Nat) (A : Matrix) :=
  ∀ i, 0 < i → i ≤ r → Valid v k (A i)

theorem unscale {v : Tape} {k : Nat} {a : Vec} {b c : Nat}
    (inv : c*b%v.n = 1) (ok : Valid v k (fun i => a i*b%v.n)) :
    Valid v k a := by
  unfold Valid at *
  rw [scale,Nat.mod_mod] at ok
  have e := mulCong _ _ _ c ok
  rw [Nat.mul_assoc,Nat.mul_assoc, Nat.mul_comm b c, ← Nat.mul_mod_mod _ (c*b),
      ← Nat.mul_mod_mod (a _) (c*b),inv,Nat.mul_one,Nat.mul_one] at e
  have eq : dot v a k % v.n = dot v a k := by cases k <;> simp [dot]
  rwa [eq] at e

theorem restore {v : Tape} {k : Nat} {a b : Vec} (pos : 0 < v.n)
    (hb : Valid v k b) (m : Nat)
    (hz : Valid v k (fun i => (a i+v.n-(m*b i)%v.n)%v.n)) : Valid v k a := by
  let c := fun i => b i*m%v.n
  let z := fun i => (a i+v.n-c i)%v.n
  have e (i) : (z i+c i)%v.n = a i%v.n := by
    have lt : c i < v.n := Nat.mod_lt _ pos
    unfold z
    rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right]
  have hc : Valid v k c := scaleValid hb m
  have h : Valid v k z := by simpa only [z,c,Nat.mul_comm m] using hz
  unfold Valid at *
  rw [← addDot v z c a e k,h,hc,Nat.mod_add_mod,Nat.add_mod_mod,e]

def swapRows (A : Matrix) (i p : Nat) := put (put A i (A p)) p (A i)
def clear (t : Tape) (B : Matrix) (p j : Nat) : Matrix :=
  let N := fun c => B p c * t.inv (B p j) % t.n
  fun a c => if a = p then N c else (B a c+t.n-(B a j*N c)%t.n)%t.n

theorem swapAll {P : Vec → Prop} {r i p : Nat} {A : Matrix}
    (pi : 0 < i) (li : i ≤ r) (pp : 0 < p) (lp : p ≤ r) :
    (∀ a, 0 < a → a ≤ r → P (swapRows A i p a)) ↔
    (∀ a, 0 < a → a ≤ r → P (A a)) := by
  constructor
  · intro h a pa la
    by_cases e : a = i
    · subst a; simpa [swapRows,put] using h p pp lp
    by_cases g : a = p
    · subst a; simpa [swapRows,put,Ne.symm e] using h i pi li
    simpa [swapRows,put,e,g] using h a pa la
  · intro h a pa la
    simp only [swapRows,put]
    split
    · exact h i pi li
    split
    · exact h p pp lp
    exact h a pa la

theorem clearIff {t v : Tape} {B : Matrix} {p j r k : Nat}
    (same : t.n = v.n) (pos : 0 < t.n) (pp : 0 < p) (lp : p ≤ r)
    (inv : B p j * t.inv (B p j) % t.n = 1) :
    Holds v k r (clear t B p j) ↔ Holds v k r B := by
  let N := fun c => B p c * t.inv (B p j) % v.n
  have top : clear t B p j p = N := by funext c; simp [clear,N,same]
  rw [same] at inv pos
  constructor
  · intro h a pa la
    have hn := h p pp lp
    rw [top] at hn
    by_cases e : a = p
    · subst a; exact unscale inv hn
    have ha := h a pa la
    simp only [clear,if_neg e,same] at ha
    exact restore pos hn (B a j) ha
  · intro h a pa la
    have hn : Valid v k N := scaleValid (h p pp lp) _
    by_cases e : a = p
    · rwa [e,top]
    simp only [clear,if_neg e,same]
    exact subValid pos (h a pa la) hn _

-- Rank uses only the coefficient block. No right-hand side or
-- interpretation of logarithms occurs in either condition.
structure Arithmetic (t : Tape) : Prop where
  one : 1 < t.n
  inv : ∀ a, a < t.n → a ≠ 0 → a * t.inv a % t.n = 1

def Coeff (t : Tape) (d : Nat) (a : Vec) :=
  ∀ c, 0 < c → c ≤ d → a c < t.n

def Canon (t : Tape) (d r : Nat) (A : Matrix) :=
  ∀ i, 0 < i → i ≤ r → Coeff t d (A i)

theorem canonOfSystem {t d r A} (h : System t d r A) : Canon t d r A :=
  fun i pi li c pc lc => (h i pi li).2 c pc (by omega)

def Zeros (r j : Nat) (s : PivotState) :=
  ∀ a, s.h < a → a ≤ r → ∀ c, 0 < c → c ≤ j → s.A a c = 0

structure Inv (t : Tape) (d r : Nat) (A : Matrix) (j : Nat) (s : PivotState) : Prop where
  sys : Canon t d r s.A
  zeros : Zeros r j s
  rel : ∀ v : Tape, t.n = v.n → ∀ k, Holds v k r s.A ↔ Holds v k r A

theorem pivotInv {t : Tape} {d r j i : Nat} {A : Matrix} {s : PivotState}
    (f : Arithmetic t) (h : Inv t d r A j s) (le : j+1 ≤ d)
    (lo : s.h+1 ≤ i) (hi : i ≤ r) (nz : s.A i (j+1) ≠ 0) :
    Inv t d r A (j+1)
      {A := clear t (swapRows s.A i (s.h+1)) (s.h+1) (j+1), h := s.h+1,
       missing := s.missing} := by
  let p := s.h+1
  let B := swapRows s.A i p
  let N := fun c => B p c * t.inv (B p (j+1)) % t.n
  have pp : 0 < p := by unfold p; omega
  have lp : p ≤ r := by unfold p; omega
  have pi : 0 < i := by omega
  have pos : 0 < t.n := Nat.lt_trans Nat.zero_lt_one f.one
  have ok : Canon t d r B :=
    (swapAll (P := Coeff t d) pi hi pp lp).mpr h.sys
  have eq : B p = s.A i := by simp [B,swapRows,put]
  have inv : N (j+1) = 1 :=
    f.inv _ ((ok p pp lp) _ (by omega) (by omega)) (by rw [eq]; exact nz)
  have prev (a) (pa : p ≤ a) (la : a ≤ r) (c) (pc : 0 < c) (lc : c ≤ j) :
      B a c = 0 := by
    unfold B swapRows
    simp only [put]
    split
    · exact h.zeros i lo hi c pc lc
    split
    · exact h.zeros p (by unfold p; omega) lp c pc lc
    exact h.zeros a (by unfold p at pa; omega) la c pc lc
  constructor
  · change Canon t d r (clear t B p (j+1))
    intro a pa la
    intro c _ _
    unfold clear; dsimp only; split <;> exact Nat.mod_lt _ pos
  · change ∀ a, p < a → a ≤ r → ∀ c, 0 < c → c ≤ j+1 → clear t B p (j+1) a c = 0
    intro a pa la c pc lc
    change (if a = p then N c else (B a c+t.n-(B a (j+1)*N c)%t.n)%t.n) = 0
    rw [if_neg (by omega)]
    by_cases e : c = j+1
    · subst c
      rw [inv,Nat.mul_one,Nat.mod_eq_of_lt ((ok a (by omega) la) _ pc (by omega)),
        Nat.add_sub_cancel_left,Nat.mod_self]
    have nc : N c = 0 := by
      unfold N; rw [prev p (by omega) lp c pc (by omega)]; simp
    rw [nc,prev a (by omega) la c pc (by omega)]; simp
  · intro v same k
    change Holds v k r (clear t B p (j+1)) ↔ _
    rw [clearIff same pos pp lp inv,← h.rel v same k]
    exact swapAll (P := Valid v k) pi hi pp lp

theorem nextScan (t r A j) :
    scan t r A (j+1) = column t r (scan t r A j) (j+1) := by
  simp [scan,List.range_succ]

theorem invariant {t : Tape} {d r : Nat} {A : Matrix}
    (f : Arithmetic t) (sys : Canon t d r A) (j : Nat) (le : j ≤ d) :
    Inv t d r A j (scan t r A j) := by
  induction j with
  | zero => exact ⟨sys,fun _ _ _ _ p l => by omega,fun _ _ _ => Iff.rfl⟩
  | succ j ih =>
    have h := ih (by omega)
    rw [nextScan]; unfold column; dsimp only
    split
    · rename_i miss
      refine ⟨h.sys,?_,h.rel⟩
      intro a pa la c pc lc
      change (scan t r A j).h < a at pa
      by_cases e : c = j+1
      · subst c
        have z := List.find?_eq_none.mp miss a (List.mem_map.mpr
          ⟨a-((scan t r A j).h+1),List.mem_range.mpr (by omega),by omega⟩)
        simpa using z
      exact h.zeros a pa la c pc (by omega)
    · rename_i i hit
      have nz := List.find?_some hit
      simp at nz
      obtain ⟨x,hx,ex⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
      have := List.mem_range.mp hx
      exact pivotInv f h le (by omega : (scan t r A j).h+1 ≤ i) (by omega) nz
end Audit.Finite.Rows
