import ScanRelation
namespace Audit.Finite.Rows
open Audit.Concrete
set_option maxHeartbeats 2000000

theorem zeroDot (v : Tape) (a : Vec) (k : Nat)
    (z : ∀ c, 0 < c → c ≤ k → a c = 0) : dot v a k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dot,ih (fun c pc lc => z c pc (by omega)),z _ (by omega) (by omega)]
    simp

theorem keepGap (t r A c k d) (le : k ≤ d)
    (gap : c ∈ (scan t r A k).missing) : c ∈ (scan t r A d).missing := by
  induction d with
  | zero => obtain rfl : k = 0 := (by omega); exact gap
  | succ d ih =>
    by_cases e : k = d+1
    · rwa [← e]
    have old := ih (by omega)
    rw [nextScan]; unfold column; dsimp only
    split
    · exact List.mem_cons_of_mem _ old
    · exact old

-- Any dependence on earlier columns forces a skip in the original scan.
theorem forcedGap {t v : Tape} {d r k : Nat} {A : Matrix}
    (f : Arithmetic t) (sys : Canon t d r A) (le : k+1 ≤ d)
    (same : t.n = v.n) (rel : Holds v k r A) :
    k+1 ∈ (scan t r A d).missing := by
  have h := invariant f sys k (by omega)
  have hv := (h.rel v same k).mpr rel
  apply keepGap t r A _ (k+1) d le
  rw [nextScan]; unfold column; dsimp only
  split
  · exact List.mem_cons_self
  · rename_i a hit
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
    have := List.mem_range.mp hx
    have pa : (scan t r A k).h < a := by omega
    have la : a ≤ r := by omega
    have eq := hv a (by omega) la
    unfold Valid at eq
    rw [zeroDot v _ k (h.zeros a pa la),← same,
      Nat.mod_eq_of_lt ((h.sys a (by omega) la) _ (by omega) (by omega))] at eq
    have nz := List.find?_some hit
    simp [← eq] at nz

-- Read the dependence on the final matrix back through the actual
-- indexed writes. This also covers empty lists and the last written row.
theorem writes {t : Tape} {d r : Nat} (P : Vec → Prop) (js : List Nat) (b : Nat) (A : Matrix) :
    (∀ a, 0 < a → a ≤ r+b+js.length → P ((js.zipIdx b |>.foldl (fun M (j,i) =>
      put M (r+1+i) (extra t d j)) A) a)) ↔
    (∀ a, 0 < a → a ≤ r+b → P (A a)) ∧ ∀ j ∈ js, P (extra t d j) := by
  induction js generalizing b A with
  | nil => simp
  | cons j js ih =>
    rw [List.zipIdx_cons,List.foldl_cons,List.length_cons,
        show r+b+(js.length+1) = r+(b+1)+js.length by omega,ih]
    constructor
    · rintro ⟨prior,tail⟩
      constructor
      · intro a pa la
        simpa only [put,if_neg (show a ≠ r+1+b by omega)] using prior a pa (by omega)
      · intro c hc
        rcases List.mem_cons.mp hc with e|m
        · subst c; simpa [put] using prior (r+1+b) (by omega) (by omega)
        exact tail c m
    · rintro ⟨old,new⟩
      refine ⟨?_,fun c hc => new c (by simp [hc])⟩
      intro a pa la
      simp only [put]
      split
      · exact new j (by simp)
      exact old a pa (by omega)

theorem completeIff {u : Budget} {t : Tape} (s : DriverState) (P : Vec → Prop)
    (full : (scan t (s.count.x.delivered+1) s.db.F u.d).h = s.count.x.delivered+1) :
    let r := s.count.x.delivered+1
    let js := (scan t r s.db.F u.d).missing
    (∀ i, 0 < i → i ≤ u.d → P (complete u t s js i)) ↔
    (∀ i, 0 < i → i ≤ r → P (s.db.F i)) ∧ ∀ j ∈ js, P (extra t u.d j) := by
  intro r js
  have size : r+0+js.reverse.length = u.d := by
    rw [List.length_reverse,Nat.add_zero]
    have eq := cols (scanShape t r s.db.F u.d)
    rw [full] at eq
    exact eq
  have e := writes (t := t) (d := u.d) (r := r) P js.reverse 0 s.db.F
  rw [size] at e
  simp only [List.mem_reverse] at e
  exact e

theorem independent {u : Budget} {t : Tape} (s : DriverState) (f : Arithmetic t)
    (sys : Canon t u.d (s.count.x.delivered+1) s.db.F)
    (full : (scan t (s.count.x.delivered+1) s.db.F u.d).h = s.count.x.delivered+1)
    (k : Nat) (le : k+1 ≤ u.d) (v : Tape) (same : t.n = v.n) :
    ¬ Holds v k u.d (complete u t s (scan t (s.count.x.delivered+1) s.db.F u.d).missing) := by
  intro h
  have read := (completeIff (u := u) s (Valid v k) full).mp h
  have gap := forcedGap f sys le same read.1
  have impossible := read.2 (k+1) gap
  have zero (c : Nat) (_ : 0 < c) (lc : c ≤ k) : extra t u.d (k+1) c = 0 := by
    simp [extra,unit,show c ≠ u.d+1 by omega,show c ≠ k+1 by omega]
  unfold Valid at impossible
  rw [zeroDot v _ _ zero,← same] at impossible
  simp [extra,unit,show k+1 ≠ u.d+1 by omega,Nat.mod_eq_of_lt f.one] at impossible

end Audit.Finite.Rows
