import ShareTrace
namespace Audit.Finite.Rows
open Audit.Concrete
set_option maxHeartbeats 2000000

def Reduced (d k : Nat) (A : Matrix) :=
  ∀ i, 0 < i → i ≤ d → ∀ j, 0 < j → j ≤ k → A i j = unit i j

theorem fullStep (t : Tape) (d : Nat) (A : Matrix) (j : Nat)
    (f : Arithmetic t) (p : 0 < j) (l : j ≤ d)
    (ok : Canon t d d A) (red : Reduced d (j-1) A)
    (i : Nat) (lo : j ≤ i) (hi : i ≤ d) (nz : A i j ≠ 0) :
    let B := put (put A i (A j)) j (A i)
    let N := fun c => B j c * t.inv (B j j) % t.n
    let M := fun a c => if a = j then N c else (B a c+t.n-(B a j*N c)%t.n)%t.n
    Canon t d d M ∧ Reduced d j M := by
  intro B N M
  have pos : 0 < t.n := Nat.lt_trans Nat.zero_lt_one f.one
  have bj : B j = A i := by simp [B,put]
  have sys : Canon t d d B := by
    intro a pa la
    simp only [B,put]
    split
    · exact ok i (by omega) hi
    · split
      · exact ok j p l
      · exact ok a pa la
  have prev : Reduced d (j-1) B := by
    intro a pa la c pc lc
    simp only [B,put]
    split
    · rw [red i (by omega) hi c pc lc]; simp [unit,show c ≠ i by omega,show c ≠ a by omega]
    · split
      · rw [red j p l c pc lc]; simp [unit,show c ≠ j by omega,show c ≠ a by omega]
      · exact red a pa la c pc lc
  have nj : N j = 1 := by
    unfold N; rw [bj]; exact f.inv _ ((ok i (by omega) hi) j p (by omega)) nz
  have old (c : Nat) (pc : 0 < c) (lc : c < j) : N c = 0 := by
    unfold N; rw [prev j p l c pc (by omega)]; simp [unit,show c ≠ j by omega]
  constructor
  · intro a _ _ c _ _
    unfold M N; split <;> exact Nat.mod_lt _ pos
  · intro a pa la c pc lc
    have bound := (sys a pa la) c pc (by omega)
    by_cases e : a = j
    · subst a; simp only [M,if_true]
      by_cases ec : c = j
      · simp [ec,nj,unit]
      · simp [old c pc (by omega),unit,ec]
    · simp only [M,if_neg e]
      by_cases ec : c = j
      · subst c
        rw [nj,Nat.mul_one,Nat.mod_eq_of_lt bound,Nat.add_sub_cancel_left,Nat.mod_self]
        simp [unit,Ne.symm e]
      · rw [old c pc (by omega),Nat.mul_zero,Nat.zero_mod,Nat.sub_zero,Nat.add_mod_right,
            Nat.mod_eq_of_lt bound]
        exact prev a pa la c pc (by omega)

theorem square {t : Tape} {d : Nat} {A : Matrix} (f : Arithmetic t)
    (sys : Canon t d d A) (k : Nat) (le : k ≤ d)
    (full : (scan t d A k).h = k) :
    Canon t d d (scan t d A k).A ∧ Reduced d k (scan t d A k).A := by
  induction k with
  | zero => exact ⟨sys,fun _ _ _ _ p l => by omega⟩
  | succ k ih =>
    have eq : scan t d A (k+1) = column t d (scan t d A k) (k+1) := by
      simp [scan,List.range_succ]
    rw [eq] at full ⊢
    have size := cols (scanShape t d A k)
    unfold column at full ⊢
    dsimp only at full ⊢
    split
    · rename_i miss; rw [miss] at full; simp only at full; omega
    · rename_i i hit
      rw [hit] at full; simp only at full
      have h : (scan t d A k).h = k := by omega
      have nz := List.find?_some hit
      simp at nz
      obtain ⟨x,hx,ex⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
      have := List.mem_range.mp hx
      obtain ⟨ok,red⟩ := ih (by omega) h
      rw [h]
      exact fullStep t d _ (k+1) f (by omega) le ok red i (by omega) (by omega) nz

theorem readback {t : Tape} {d : Nat} {A : Matrix} (f : Field t d)
    (sys : System t d d A) (full : (scan t d A d).h = d) :
    ∀ j < d, (scan t d A d).A (j+1) (d+1) = t.log (t.Y (j+1)) := by
  intro j hj
  have ar : Arithmetic t := ⟨f.one,f.inv⟩
  have can := canonOfSystem sys
  have red := (square ar can d (by omega) full).2
  have hv := ((invariant ar can d (by omega)).rel t rfl d).mpr
    (fun a pa la => (sys a pa la).1)
  have eq := hv (j+1) (by omega) hj
  have bound : (scan t d A d).A (j+1) (d+1) < t.n := by
    cases d with
    | zero => omega
    | succ d =>
      rw [nextScan] at full ⊢
      have size := cols (scanShape t (d+1) A d)
      unfold column at full ⊢
      dsimp only at full ⊢
      split
      · rename_i miss; rw [miss] at full; simp only at full; omega
      · dsimp only; split <;> exact Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one ar.one)
  unfold Valid at eq
  rw [basisDot t _ (j+1) d (by omega) (red (j+1) (by omega) hj),if_pos (show j+1 ≤ d from hj),
      Nat.mod_eq_of_lt (f.logs _ (by omega) hj),
      Nat.mod_eq_of_lt bound] at eq
  exact eq.symm

-- If the next pivot is absent, the first k columns are already unit
-- columns. Entries 1..k of column k+1 therefore give its coefficients.
theorem fullOfIndependent {t : Tape} {d : Nat} {A : Matrix} (f : Arithmetic t)
    (sys : Canon t d d A)
    (ind : ∀ k, k+1 ≤ d → ∀ v : Tape, t.n = v.n → ¬ Holds v k d A)
    (j : Nat) (le : j ≤ d) : (scan t d A j).h = j := by
  induction j with
  | zero => rfl
  | succ k ih =>
    have full := ih (by omega)
    have red := (square f sys k (by omega) full).2
    rw [nextScan]; unfold column; dsimp only
    split
    · rename_i miss
      let B := (scan t d A k).A
      let v := {t with Y := id, log := fun i => B i (k+1)}
      apply False.elim
      apply ind k le v rfl
      apply ((invariant f sys k (by omega)).rel v rfl k).mp
      intro i pi li
      unfold Valid
      rw [basisDot v _ i k pi (red i pi li)]
      split
      · rfl
      · rename_i tail
        have z := List.find?_eq_none.mp miss i (List.mem_map.mpr
          ⟨i-(k+1),List.mem_range.mpr (by omega),by omega⟩)
        simp at z
        rw [z,Nat.zero_mod]
    · exact congrArg Nat.succ full

theorem secondFull {u : Budget} {t : Tape} (s : DriverState) (f : Arithmetic t)
    (sys : Canon t u.d (s.count.x.delivered+1) s.db.F)
    (first : (scan t (s.count.x.delivered+1) s.db.F u.d).h = s.count.x.delivered+1) :
    (scan t u.d (complete u t s (scan t (s.count.x.delivered+1) s.db.F u.d).missing)
      u.d).h = u.d :=
  by
    apply fullOfIndependent f _ (independent (u := u) s f sys first) u.d (Nat.le_refl _)
    apply (completeIff (u := u) s (Coeff t u.d) first).mpr
    refine ⟨sys,?_⟩
    intro j _ c _ lc
    have := f.one
    simp only [extra,if_neg (show c ≠ u.d+1 by omega),unit]
    split <;> omega

#print axioms secondFull

-- The pivot columns are fixed by replay. The remaining protocol
-- obligation is a nonzero terminal coefficient after eliminating them.
def Nonzero {u : Budget} (x : Path u) (ok : accepted x) (one : 1 < x.tape.n) :=
  let r := (replay x).count.x.delivered
  ∃ (c : Nat) (pc : 0 < c) (lc : c ≤ u.d),
    ((replayPorts x ok).residue one c pc lc r (Nat.le_refl _)).val
      ((replay x).db.F (r+1)) ≠ 0

structure Inputs {u : Budget} (x : Path u) (ok : accepted x) : Prop where
  field : Field x.tape u.d
  original : System x.tape u.d ((replay x).count.x.delivered+1) (replay x).db.F
  residual : Nonzero x ok field.one

theorem firstHeight {u : Budget} (x : Path u) {ok : accepted x} (h : Inputs x ok) :
    (scan x.tape ((replay x).count.x.delivered+1) (replay x).db.F u.d).h =
      (replay x).count.x.delivered+1 :=
  firstFull ⟨h.field.one,h.field.inv⟩ (canonOfSystem h.original) ⟨replayPorts x ok,h.residual⟩

theorem certificate {u : Budget} (x : Path u) {ok : accepted x} (h : Inputs x ok) : Extracts x := by
  have first := firstHeight x h
  have full := secondFull (u := u) (replay x) ⟨h.field.one,h.field.inv⟩
    (canonOfSystem h.original) first
  exact ⟨first,full,readback h.field (completed (u := u) (replay x) h.field h.original first) full⟩

#print axioms firstHeight
#print axioms certificate
end Audit.Finite.Rows
