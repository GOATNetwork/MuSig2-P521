import Reduction

namespace Audit.Finite.Rows
open Audit.Concrete
set_option maxHeartbeats 1000000

def dot (t : Tape) (a : Vec) : Nat → Nat
  | 0 => 0
  | k+1 => (dot t a k + a (k+1) * t.log (t.Y (k+1))) % t.n

def Valid (t : Tape) (d : Nat) (a : Vec) :=
  dot t a d = a (d+1) % t.n

theorem addCong (n a b c d : Nat) (e : a%n = b%n) (f : c%n = d%n) :
    (a+c)%n = (b+d)%n := by rw [Nat.add_mod a, e, f, ← Nat.add_mod]

theorem mulCong (n a b c : Nat) (e : a%n = b%n) :
    a*c%n = b*c%n := by rw [← Nat.mod_mul_mod, e, Nat.mod_mul_mod]

theorem scale (t : Tape) (a : Vec) (b : Nat) (d : Nat) :
    dot t (fun i => a i*b%t.n) d = dot t a d*b%t.n := by
  induction d with
  | zero => simp [dot]
  | succ k ih =>
    rw [dot,dot,ih,Nat.mod_mul_mod,Nat.add_mul]
    apply addCong
    · simp
    · rw [Nat.mod_mul_mod,Nat.mul_right_comm]

theorem scaleValid {t : Tape} {d : Nat} {a : Vec} (ok : Valid t d a) (b : Nat) :
    Valid t d (fun i => a i*b%t.n) := by
  unfold Valid at *
  rw [scale,ok,Nat.mod_mul_mod,Nat.mod_mod]

theorem addDot (t : Tape) (a b c : Vec)
    (e : ∀ i, (a i+b i)%t.n = c i%t.n) (d : Nat) :
    (dot t a d + dot t b d)%t.n = dot t c d := by
  induction d with
  | zero => simp [dot]
  | succ k ih =>
    rw [dot,dot,dot,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_add_add_comm]
    apply addCong
    · rw [ih]; cases k <;> simp [dot]
    · rw [← Nat.add_mul]; exact mulCong _ _ _ _ (e _)

theorem cancel (n a b c : Nat) (pos : 0 < n) (eq : (a+c)%n = (b+c)%n) :
    a%n = b%n := by
  have m := Nat.mod_lt c pos
  have h := addCong n (a+c) (b+c) (n-c%n) (n-c%n) eq rfl
  rw [Nat.add_assoc,Nat.add_assoc,← Nat.add_mod_mod a,← Nat.add_mod_mod b] at h
  have e : (c+(n-c%n))%n = 0 := by
    rw [← Nat.mod_add_mod,Nat.add_sub_of_le (by omega),Nat.mod_self]
  simpa [e] using h

theorem subValid {t : Tape} {d : Nat} {a b : Vec} (pos : 0 < t.n)
    (ha : Valid t d a) (hb : Valid t d b) (m : Nat) :
    Valid t d (fun i => (a i+t.n-(m*b i)%t.n)%t.n) := by
  let c := fun i => b i*m%t.n
  let z := fun i => (a i+t.n-c i)%t.n
  have e (i) : (z i+c i)%t.n = a i%t.n := by
    have lt : c i < t.n := Nat.mod_lt _ pos
    unfold z
    rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right]
  have eq := addDot t z c a e d
  have hc : Valid t d c := scaleValid hb m
  unfold Valid at *
  rw [hc,Nat.add_mod_mod,ha,← e (d+1)] at eq
  have r := cancel _ _ _ _ pos eq
  have red : dot t z d % t.n = dot t z d := by cases d <;> simp [dot]
  rw [red] at r
  simpa only [z,c,Nat.mul_comm m] using r

theorem basisDot (t : Tape) (a : Vec) (i k : Nat) (hi : 0 < i)
    (eq : ∀ j, 0 < j → j ≤ k → a j = unit i j) :
    dot t a k = if i ≤ k then t.log (t.Y i)%t.n else 0 := by
  induction k with
  | zero => simp [dot, Nat.not_le.mpr hi]
  | succ k ih =>
    rw [dot,ih (fun j p h => eq j p (by omega)),eq _ (by omega) (by omega)]
    by_cases same : k+1 = i
    · subst i; simp [unit,show ¬ k+1 ≤ k by omega]
    · have e : i ≤ k+1 ↔ i ≤ k := by omega
      simp [unit,same,e]; split <;> simp

def Good (t : Tape) (d : Nat) (a : Vec) :=
  Valid t d a ∧ ∀ j, 0 < j → j ≤ d+1 → a j < t.n

def System (t : Tape) (d r : Nat) (A : Matrix) :=
  ∀ i, 0 < i → i ≤ r → Good t d (A i)

structure Field (t : Tape) (d : Nat) : Prop where
  one : 1 < t.n
  inv : ∀ a, a < t.n → a ≠ 0 → a * t.inv a % t.n = 1
  logs : ∀ j, 0 < j → j ≤ d → t.log (t.Y j) < t.n

def extra (t : Tape) (d j : Nat) : Vec :=
  fun c => if c = d+1 then t.log (t.Y j) else unit j c

theorem extraGood {t : Tape} {d j} (f : Field t d) (p : 0 < j) (l : j ≤ d) :
    Good t d (extra t d j) := by
  constructor
  · unfold Valid
    rw [basisDot t (extra t d j) j d p (fun c _ h => if_neg (by omega)),if_pos l]
    simp [extra]
  · intro c _ _
    have := f.one
    have := f.logs j p l
    unfold extra unit
    split <;> try split
    all_goals omega

theorem gaps (t r A d) :
    ∀ j ∈ (scan t r A d).missing, 0 < j ∧ j ≤ d := by
  induction d with
  | zero => simp [scan]
  | succ d ih =>
    have e : scan t r A (d+1) = column t r (scan t r A d) (d+1) := by
      simp [scan,List.range_succ]
    rw [e]; unfold column; dsimp only
    split
    · intro j hj; cases List.mem_cons.mp hj with
      | inl e => omega
      | inr m => have := ih j m; omega
    · intro j hj; have := ih j hj; omega

theorem appendRows {t : Tape} {d} (f : Field t d) (r : Nat) (js : List Nat)
    (ok : ∀ j ∈ js, 0 < j ∧ j ≤ d) (k : Nat) (A : Matrix)
    (sys : System t d (r+k) A) :
    System t d (r+k+js.length) (js.zipIdx k |>.foldl (fun M (j,i) =>
      put M (r+1+i) (extra t d j)) A) := by
  induction js generalizing k A with
  | nil => simpa using sys
  | cons j js ih =>
    rw [List.zipIdx_cons,List.foldl_cons,List.length_cons,
        show r+k+(js.length+1) = r+(k+1)+js.length by omega]
    apply ih (fun a h => ok a (by simp [h]))
    intro i pi li
    simp only [put]
    split
    · exact extraGood f (ok j (by simp)).1 (ok j (by simp)).2
    · apply sys i pi; omega

theorem completed {u : Budget} {t : Tape} (s : DriverState) (f : Field t u.d)
    (sys : System t u.d (s.count.x.delivered+1) s.db.F)
    (h : (scan t (s.count.x.delivered+1) s.db.F u.d).h = s.count.x.delivered+1) :
    System t u.d u.d (complete u t s (scan t (s.count.x.delivered+1) s.db.F u.d).missing) := by
  let r := s.count.x.delivered+1
  let js := (scan t r s.db.F u.d).missing
  have size : r+0+js.reverse.length = u.d := by
    rw [List.length_reverse,Nat.add_zero]
    have eq := cols (scanShape t r s.db.F u.d)
    rw [h] at eq
    exact eq
  have e := appendRows f r js.reverse (fun j hj =>
    gaps t r s.db.F u.d j (List.mem_reverse.mp hj)) 0 s.db.F sys
  rw [size] at e
  exact e

end Audit.Finite.Rows
