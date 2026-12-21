import RosterLog
set_option exponentiation.threshold 600
namespace Audit.Finite.Provenance
open Audit.Concrete Adaptive
variable {u : Budget}

def read (t : Tape) : Address → Nat
  | .digest k => t.digest k
  | .weight d p => t.weight d p
  | .binding k => t.binding k
  | .challenge k => t.challenge k
  | .reserve _ => 0

def origin (t : Tape) (m : Nat) (z : Comparison) :=
  z.raw = read t z.address ∧ alphabet z.address = m ∧
  ∀ n, z.address ≠ .reserve n

def valid (t : Tape) (m : Nat) (xs : List Comparison) :=
  ∀ z ∈ xs, origin t m z

theorem append {t m xs ys} (a : valid t m xs) (b : valid t m ys) :
    valid t m (xs ++ ys) := fun z hz => (List.mem_append.mp hz).elim (a z) (b z)

theorem empty (t m) : valid t m [] := by simp [valid]

theorem digest (t : Tape) (is : List (Input u)) (st : DriverState) (h : Audit.Finite.History)
    (ok : valid t (2^512) h.checks) :
    valid t (2^512) (collect t is st h).checks := by
  induction is generalizing st h with
  | nil => exact ok
  | cons i is ih =>
    simp only [collect]
    apply ih
    split
    · simp only [record]
      split
      · exact ok
      · split
        · apply append ok
          intro z hz
          obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
          exact ⟨rfl,rfl,by simp⟩
        · exact ok
    · exact ok

theorem binding (t : Tape) (is : List (Input u)) (st : DriverState) (h : Binding.Book)
    (ok : valid t (2^528) h.checks) :
    valid t (2^528) (Binding.replayBook t is st h).checks := by
  induction is generalizing st h with
  | nil => exact ok
  | cons i is ih =>
    simp only [Binding.replayBook]
    apply ih
    split
    · have reg : valid t (2^528) (Binding.register t st i (answer t st i).tag h).checks := by
        unfold Binding.register; split <;> exact ok
      simp only [Binding.observe]
      split
      · rw [Binding.snapshot]
        apply append reg
        intro z hz
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
        exact ⟨rfl,rfl,by simp⟩
      · split
        · unfold Binding.remember; split <;> exact reg
        · exact reg
    · exact ok

theorem challenge (t : Tape) (is : List (Input u)) (st : DriverState) (h : Challenge.History)
    (ok : valid t (2^256) h.checks) :
    valid t (2^256) (Challenge.replayHistory t is st h).checks := by
  induction is generalizing st h with
  | nil => exact ok
  | cons i is ih =>
    simp only [Challenge.replayHistory]
    apply ih
    split
    · simp only [Challenge.observe]
      apply append ok
      split
      · intro z hz
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
        exact ⟨rfl,rfl,by simp⟩
      · exact empty _ _
    · exact ok

open RosterLog
theorem pivot (t : Tape) (ps : List Point) (f : Column → Nat) (rhs : Nat)
    (z : Comparison) (hz : affine t (columns t ps) f rhs = some z) :
    origin t (2^528) z := by
  unfold affine at hz
  cases e : (columns t ps).find? (fun a => a.index != 1 && f a % t.n != 0) with
  | none => simp [e] at hz
  | some a =>
    have ne := List.find?_some e
    simp only [Bool.and_eq_true,bne_iff_ne] at ne
    simp [e] at hz
    subst z
    obtain ⟨⟨p,j⟩,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    have nj : j ≠ 1 := ne.1
    exact ⟨by simp [read,nj],rfl,by simp⟩

theorem batch (t : Tape) (ps : List Point) (h : Book) (s : Nat) :
    valid t (2^528) (tests t (columns t ps) h s) := by
  intro z hz
  simp only [tests,List.mem_append,List.mem_filterMap,List.mem_flatMap] at hz
  rcases hz with ((⟨q,_,e⟩ | ⟨j,_,e⟩) | ⟨w,_,j,_,e⟩) | hz
  · exact pivot t ps _ _ _ e
  · exact pivot t ps _ _ _ e
  · simp only [second] at e
    split at e
    · exact pivot t ps _ _ _ e
    · contradiction
  · have e := Option.mem_toList.mp hz
    unfold third at e
    cases a : (List.range s).mapM (product t.n h.hist (columns t ps)) with
    | none => simp [a] at e
    | some hs =>
      simp [a] at e
      exact pivot t ps _ _ _ e

theorem roster (t : Tape) (is : List (Input u)) (st : DriverState) (h : Book)
    (ok : valid t (2^528) h.checks) :
    valid t (2^528) (replayBook t is st h).checks := by
  induction is generalizing st h with
  | nil => exact ok
  | cons i is ih =>
    simp only [replayBook]
    apply ih
    split
    · simp only [observe]
      apply append ok
      split
      · exact batch _ _ _ _
      · exact empty _ _
    · exact ok

def rows (k : Kind) (x : Path u) :=
  match k with
  | .digest => digestLog x
  | .roster => RosterLog.log x
  | .binding => Binding.log x
  | .challenge => Challenge.log x

def width : Kind → Nat
  | .digest => 2^512
  | .challenge => 2^256
  | .roster | .binding => 2^528

theorem allRows (k : Kind) (x : Path u) : valid x.tape (width k) (rows k x) := by
  cases k with
  | digest => exact digest x.tape (selected x) {} {} (empty _ _)
  | roster => exact roster x.tape (selected x) {} {} (empty _ _)
  | binding => exact binding x.tape (selected x) {} {} (empty _ _)
  | challenge => exact challenge x.tape (selected x) {} {} (empty _ _)

#print axioms allRows
end Audit.Finite.Provenance
