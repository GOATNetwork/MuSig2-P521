import ScanRows
namespace Audit.Finite.Rows
open Audit.Concrete
set_option maxHeartbeats 2000000

def Reduced (d k : Nat) (A : Matrix) :=
  ∀ i, 0 < i → i ≤ d → ∀ j, 0 < j → j ≤ k → A i j = unit i j

theorem fullStep (t : Tape) (d : Nat) (A : Matrix) (j : Nat)
    (f : Field t d) (p : 0 < j) (l : j ≤ d)
    (ok : System t d d A) (red : Reduced d (j-1) A)
    (i : Nat) (lo : j ≤ i) (hi : i ≤ d) (nz : A i j ≠ 0) :
    let B := put (put A i (A j)) j (A i)
    let N := fun c => B j c * t.inv (B j j) % t.n
    let M := fun a c => if a = j then N c else (B a c+t.n-(B a j*N c)%t.n)%t.n
    System t d d M ∧ Reduced d j M := by
  intro B N M
  have pos : 0 < t.n := Nat.lt_trans Nat.zero_lt_one f.one
  have bj : B j = A i := by simp [B,put]
  have sys : System t d d B := by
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
    unfold N; rw [bj]; exact f.inv _ ((ok i (by omega) hi).2 j p (by omega)) nz
  have old (c : Nat) (pc : 0 < c) (lc : c < j) : N c = 0 := by
    unfold N; rw [prev j p l c pc (by omega)]; simp [unit,show c ≠ j by omega]
  have nv : Valid t d N := scaleValid (sys j p l).1 _
  constructor
  · intro a pa la
    by_cases e : a = j
    · have eq : M a = N := by funext c; simp [M,e]
      rw [eq]; exact ⟨nv,fun _ _ _ => Nat.mod_lt _ pos⟩
    · simp only [M,if_neg e]
      exact ⟨subValid pos (sys a pa la).1 nv _,fun _ _ _ => Nat.mod_lt _ pos⟩
  · intro a pa la c pc lc
    have bound := (sys a pa la).2 c pc (by omega)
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

theorem square {t : Tape} {d : Nat} {A : Matrix} (f : Field t d)
    (sys : System t d d A) (k : Nat) (le : k ≤ d)
    (full : (scan t d A k).h = k) :
    System t d d (scan t d A k).A ∧ Reduced d k (scan t d A k).A := by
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
  obtain ⟨ok,red⟩ := square f sys d (by omega) full
  obtain ⟨eq,bound⟩ := ok (j+1) (by omega) hj
  unfold Valid at eq
  rw [basisDot t _ (j+1) d (by omega) (red (j+1) (by omega) hj),if_pos (show j+1 ≤ d from hj),
      Nat.mod_eq_of_lt (f.logs _ (by omega) hj),
      Nat.mod_eq_of_lt (bound (d+1) (by omega) (by omega))] at eq
  exact eq.symm

-- Only original rows are required to satisfy the recorded equations.
-- No row invariant or solution word is assumed for either scan result.
structure Inputs {u : Budget} (x : Path u) : Prop where
  field : Field x.tape u.d
  original : System x.tape u.d ((replay x).count.x.delivered+1) (replay x).db.F
  first : (scan x.tape ((replay x).count.x.delivered+1) (replay x).db.F u.d).h =
    (replay x).count.x.delivered+1
  second :
    let s := replay x
    let js := (scan x.tape (s.count.x.delivered+1) s.db.F u.d).missing
    (scan x.tape u.d (complete u x.tape s js) u.d).h = u.d

theorem certificate {u : Budget} (x : Path u) (h : Inputs x) : Extracts x :=
  ⟨h.first,h.second,readback h.field (completed (u := u) (replay x) h.field h.original h.first) h.second⟩

#print axioms certificate
end Audit.Finite.Rows
