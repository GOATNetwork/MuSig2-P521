import ScanPivot
namespace Audit.Finite.Rows
open Audit.Concrete
set_option maxHeartbeats 2000000
namespace Sessions

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f k

theorem plus (f g : Nat → Nat) (k : Nat) :
    total (fun i => f i + g i) k = total f k + total g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total,ih]; omega

theorem empty (f : Nat → Nat) (k : Nat) (z : ∀ i < k, f i = 0) : total f k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total,z k (by omega),ih (fun i l => z i (by omega)),Nat.add_zero]

theorem single (f : Nat → Nat) (k a : Nat) (la : a < k)
    (z : ∀ i < k, i ≠ a → f i = 0) : total f k = f a := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total]
    by_cases e : k = a
    · subst a; rw [empty f k (fun i l => z i (by omega) (by omega)),Nat.zero_add]
    rw [z k (by omega) e,Nat.add_zero,ih (by omega) (fun i l => z i (by omega))]

theorem congrMod (n : Nat) (f g : Nat → Nat) (k : Nat)
    (eq : ∀ i < k, f i%n = g i%n) : total f k%n = total g k%n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total,total]
    exact addCong _ _ _ _ _ (ih (fun i l => eq i (by omega))) (eq k (by omega))

theorem transpose (f : Nat → Nat → Nat) (r s : Nat) :
    total (fun j => total (fun i => f i j) r) s =
      total (fun i => total (f i) s) r := by
  induction r with
  | zero => exact empty _ _ (fun _ _ => rfl)
  | succ r ih =>
    simp only [total,plus,ih]

variable {u : Budget}
abbrev count (x : Path u) := (replay x).count.x.delivered
abbrev mat (x : Path u) := (replay x).db.F
abbrev terminal (x : Path u) := mat x (count x+1)
def slot (x : Path u) (i : Nat) := (annotate x.tape (selected x)).2 (i+1) - 1

theorem keySlot (x : Path u) (ok : accepted x) (i : Nat) (hi : i < count x) :
    slot x i < u.s ∧ (replayPorts x ok).key (i+1) = 2*slot x i+2 := by
  have h := (annotation x.tape (selected x)).2.past (i+1) (by omega) hi
  have lim : (process x.tape (selected x)).count.x.starts ≤ u.s := ok.2.1
  simp only [slot,replayPorts]; omega

theorem slotInj (x : Path u) (i j : Nat) (hi : i < count x) (hj : j < count x)
    (eq : slot x i = slot x j) : i = j := by
  have h := (annotation x.tape (selected x)).2
  have a := h.past (i+1) (by omega) hi
  have b := h.past (j+1) (by omega) hj
  unfold slot at eq
  have := h.unique (i+1) (by omega) hi (j+1) (by omega) hj (by omega)
  omega

def weight (x : Path u) (j : Nat) :=
  total (fun i => if slot x i = j then mat x (i+1) 1 else 0) (count x)

theorem delivered (x : Path u) (i : Nat) (hi : i < count x) :
    weight x (slot x i) = mat x (i+1) 1 := by
  unfold weight
  rw [single _ _ i hi]
  · simp
  intro j hj ne
  exact if_neg (fun eq => ne (slotInj x j i hj hi eq))

theorem reindex (x : Path u) (ok : accepted x) (V : Vec) :
    total (fun j => weight x j * V (2*j+2)) u.s =
      total (fun i => mat x (i+1) 1 * V ((replayPorts x ok).key (i+1))) (count x) := by
  let f := fun i j => if slot x i = j then mat x (i+1) 1 * V (2*j+2) else 0
  have col (j : Nat) : weight x j * V (2*j+2) = total (fun i => f i j) (count x) := by
    unfold weight
    generalize count x = r
    induction r with
    | zero => simp [total]
    | succ r ih => rw [total,Nat.add_mul,ih,total]; unfold f; split <;> simp
  have row (i : Nat) (hi : i < count x) :
      total (f i) u.s = mat x (i+1) 1 * V ((replayPorts x ok).key (i+1)) := by
    obtain ⟨l,e⟩ := keySlot x ok i hi
    rw [single _ _ _ l (fun j _ ne => if_neg (Ne.symm ne)),e]
    simp [f]
  simp only [col]
  rw [transpose]
  generalize he : count x = r
  have le : r ≤ count x := by omega
  clear he
  induction r with
  | zero => rfl
  | succ r ih => rw [total,total,ih (by omega),row r le]

theorem conserve (n a b v : Nat) (pos : 0 < n) :
    ((a + v%n*(n-b%n)%n)%n + b*v)%n = a%n := by
  have lt := Nat.mod_lt b pos
  rw [Nat.mod_add_mod,Nat.add_assoc,← Nat.add_mod_mod a,Nat.mod_add_mod,
    ← Nat.mod_add_mod (v%n*(n-b%n)),Nat.mod_mul_mod,Nat.mod_add_mod,Nat.mul_comm b v,← Nat.add_mod_mod (v*(n-b%n)),
    ← Nat.mul_mod_mod v b, Nat.add_mod_mod (v*(n-b%n)),← Nat.mul_add,Nat.sub_add_cancel (by omega),
    Nat.mul_mod_left,Nat.add_zero]

theorem residueSum (x : Path u) (ok : accepted x) (one : 1 < x.tape.n) (V : Vec)
    (k : Nat) (l : k ≤ count x) :
    let p := replayPorts x ok
    ((p.residue one 1 (by decide) (by unfold Budget.d; omega) k l).val V +
      total (fun i => mat x (i+1) 1 * V (p.key (i+1))) k)%x.tape.n = V 1%x.tape.n := by
  induction k with
  | zero => simp [Ports.residue,Form.coord,total]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [total,Nat.add_comm (total _ k),← Nat.add_assoc,← Nat.mod_add_mod]
    simp only [Ports.residue,Form.plus,Form.times,Form.coord]
    rw [conserve _ _ _ _ (Nat.lt_trans Nat.zero_lt_one one),Nat.mod_add_mod]
    exact ih (by omega)

#print axioms reindex
#print axioms residueSum
end Sessions
end Audit.Finite.Rows
