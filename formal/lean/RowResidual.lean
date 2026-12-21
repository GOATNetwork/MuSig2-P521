import ScanFirst
namespace Audit.Finite.Rows
open Audit.Concrete
set_option maxHeartbeats 2000000

structure Form (n d : Nat) where
  val : Vec → Nat
  small : ∀ a, val a < n
  zero : ∀ a, (∀ j, 0 < j → j ≤ d → a j = 0) → val a = 0
  mul : ∀ a m, val (fun j => a j*m%n) = val a*m%n
  add : ∀ a b c, (∀ j, (a j+b j)%n = c j%n) → (val a+val b)%n = val c

namespace Form
variable {n d : Nat}
def coord (pos : 0 < n) (j : Nat) (p : 0 < j) (l : j ≤ d) : Form n d where
  val a := a j%n
  small _ := Nat.mod_lt _ pos
  zero a z := by simp [z j p l]
  mul a m := by simp [Nat.mod_mul_mod]
  add a b c eq := by rw [Nat.mod_add_mod,Nat.add_mod_mod,eq]

def times (L : Form n d) (m : Nat) : Form n d where
  val a := L.val a*m%n
  small a := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (L.small a))
  zero a z := by simp [L.zero a z]
  mul a b := by rw [L.mul,Nat.mod_mul_mod,Nat.mod_mul_mod,Nat.mul_right_comm]
  add a b c e := by
    rw [Nat.mod_add_mod,Nat.add_mod_mod,← Nat.add_mul,← Nat.mod_mul_mod,L.add a b c e]

def plus (L R : Form n d) : Form n d where
  val a := (L.val a+R.val a)%n
  small a := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (L.small a))
  zero a z := by simp [L.zero a z,R.zero a z]
  mul a b := by rw [L.mul,R.mul,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod,Nat.add_mul]
  add a b c e := by
    rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_add_add_comm,
      ← Nat.mod_add_mod,← Nat.add_mod_mod,L.add a b c e,R.add a b c e]

def equal (L R : Form n d) : Test n d where
  van a := L.val a = R.val a
  zero a z := by rw [L.zero a z,R.zero a z]
  mul a m z := by rw [L.mul,R.mul,z]
  add a b c e z := by
    rw [← L.add a b c e,← R.add a b c e,z]
    constructor
    · intro h; rw [h]
    · intro h
      have eq := cancel _ _ _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (L.small a)) h
      rwa [Nat.mod_eq_of_lt (L.small a),Nat.mod_eq_of_lt (R.small a)] at eq

def kernel (L : Form n d) : Test n d where
  van a := L.val a = 0
  zero := L.zero
  mul a m h := by simp [L.mul,h]
  add a b c e z := by rw [← L.add a b c e,z,Nat.add_zero,Nat.mod_eq_of_lt (L.small a)]
end Form

-- One pivot coordinate per delivered share. No condition on the last
-- row is imposed here. The remaining columns are unrestricted.
structure Ports (d r : Nat) (A : Matrix) where
  key : Nat → Nat
  range : ∀ i, 0 < i → i ≤ r → 0 < key i ∧ key i ≤ d
  unitBlock : ∀ a, 0 < a → a ≤ r → ∀ i, 0 < i → i ≤ r →
    A a (key i) = unit i a

theorem separateLast {n d r : Nat} {A : Matrix} (one : 1 < n) (p : Ports d r A)
    (L : Form n d) (off : ∀ a, 0 < a → a ≤ r → L.val (A a) = 0)
    (nz : L.val (A (r+1)) ≠ 0) : Separate n d (r+1) 0 A := by
  intro i pi li
  by_cases last : i = r+1
  · subst i
    refine ⟨L.kernel,?_⟩
    intro a pa la
    change L.val (A a) = 0 ↔ _
    by_cases e : a = r+1
    · simp [e,nz]
    simp [off a pa (by omega),e]
  have hi : i ≤ r := by omega
  let E := Form.coord (Nat.lt_trans Nat.zero_lt_one one) (p.key i)
    (p.range i pi hi).1 (p.range i pi hi).2
  refine ⟨(E.times (L.val (A (r+1)))).equal (L.times (E.val (A (r+1)))),?_⟩
  intro a pa la
  change E.val (A a)*L.val (A (r+1))%n = L.val (A a)*E.val (A (r+1))%n ↔ _
  by_cases e : a = r+1
  · subst a; rw [Nat.mul_comm]; simp [Ne.symm last]
  have h : a ≤ r := by omega
  have eq : E.val (A a) = unit i a := by
    simp [E,Form.coord,p.unitBlock a pa h i pi hi,unit]
    split <;> simp [Nat.mod_eq_of_lt one]
  rw [eq,off a pa h]
  by_cases same : a = i <;> simp [unit,same,Nat.mod_eq_of_lt (L.small _),nz]

namespace Ports
variable {d r : Nat} {A : Matrix} (p : Ports d r A)
-- Eliminate the recorded pivot coordinates from column c.
def residue {n : Nat} (one : 1 < n) (c : Nat) (pc : 0 < c) (lc : c ≤ d) :
    (k : Nat) → k ≤ r → Form n d
  | 0, _ => Form.coord (by omega) c pc lc
  | k+1, h =>
    let E := Form.coord (Nat.lt_trans Nat.zero_lt_one one) (p.key (k+1))
      (p.range _ (by omega) h).1 (p.range _ (by omega) h).2
    (residue one c pc lc k (by omega)).plus (E.times (n-A (k+1) c%n))

theorem residualShare {n : Nat} (one : 1 < n) (c : Nat) (pc : 0 < c) (lc : c ≤ d)
    (i : Nat) (pi : 0 < i) (li : i ≤ r) (k : Nat) (hk : k ≤ r) :
    (p.residue one c pc lc k hk).val (A i) = if i ≤ k then 0 else A i c%n := by
  induction k with
  | zero => simp [residue,Form.coord,show ¬ i ≤ 0 by omega]
  | succ k ih =>
    simp only [residue,Form.plus,Form.times,Form.coord,ih (by omega),
      p.unitBlock i pi li (k+1) (by omega) hk,unit]
    by_cases e : i = k+1
    · subst i
      have lt := Nat.mod_lt (A (k+1) c) (Nat.lt_trans Nat.zero_lt_one one)
      rw [if_neg (show ¬ k+1 ≤ k by omega),if_pos rfl,Nat.mod_eq_of_lt one,Nat.one_mul,
          Nat.add_mod_mod,Nat.add_sub_of_le (by omega),Nat.mod_self,if_pos (by omega)]
    · simp only [if_neg e,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,show i ≤ k+1 ↔ i ≤ k by omega]
      split <;> simp
end Ports

def Residual {n : Nat} {d r : Nat} (one : 1 < n) (A : Matrix) :=
  ∃ (p : Ports d r A) (c : Nat) (pc : 0 < c) (lc : c ≤ d),
    (p.residue one c pc lc r (Nat.le_refl _)).val (A (r+1)) ≠ 0

theorem firstFull {t : Tape} {d r : Nat} {A : Matrix} (ar : Arithmetic t)
    (can : Canon t d (r+1) A) (res : Residual (d := d) (r := r) ar.one A) :
    (scan t (r+1) A d).h = r+1 := by
  obtain ⟨p,c,pc,lc,nz⟩ := res
  apply firstOfSeparate ar can
  apply separateLast ar.one p _ _ nz
  intro i pi li
  rw [p.residualShare ar.one c pc lc i pi li,if_pos li]
#print axioms firstFull
end Audit.Finite.Rows
