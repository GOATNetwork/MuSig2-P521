import Transaction
namespace Audit.Finite.Selection
open Audit.Concrete
variable {u : Budget}

-- A local check on the original execution only. The next policy input
-- and the entire second transcript are derived below.
def unchanged (t t' : Tape) (st : DriverState) : List (Input u) → Prop
  | [] => True
  | i::xs => stepRequest t st i = stepRequest t' st i ∧
      unchanged t t' (stepRequest t st i) xs

theorem replayPolicy (t t' : Tape) (pk : t.Y 1 = t'.Y 1)
    (ask : Policy u) (fuel : Nat) (st : DriverState) (xs : List (Input u))
    (i : Input u) (ys : List (Input u))
    (h : (play t (oracleShare t) ask fuel st).1 = xs ++ i::ys)
    (safe : unchanged t t' st xs) :
    (xs.foldl (stepRequest t) st = xs.foldl (stepRequest t') st) ∧
    ∃ zs, (play t' (oracleShare t') ask fuel st).1 = xs ++ i::zs := by
  induction fuel generalizing st xs with
  | zero => cases xs <;> simp [play] at h
  | succ fuel ih =>
    simp only [play] at h ⊢
    rw [← pk]
    split at h
    · rename_i live
      rw [if_pos live]
      split at h
      · cases xs <;> simp at h
      · rename_i j hj
        cases xs with
        | nil =>
          simp only [List.nil_append,List.cons.injEq] at h
          obtain ⟨rfl,_⟩ := h
          exact ⟨rfl,_,rfl⟩
        | cons k xs =>
          simp only [List.cons_append,List.cons.injEq] at h
          obtain ⟨rfl,tail⟩ := h
          obtain ⟨hd,rest⟩ := safe
          obtain ⟨eq,zs,after⟩ := ih (stepRequest t st j) xs tail rest
          rw [hd] at after
          refine ⟨?_,zs,?_⟩
          · simp only [List.foldl_cons,← hd]
            exact eq
          · exact congrArg (List.cons j) after
    · cases xs <;> simp at h

theorem reached (base : Tape) (f g : Adaptive.Table Adaptive.Address)
    (ask : Policy u) (fuel time : Nat) (xs : List (Input u)) (i : Input u)
    (ys : List (Input u)) :
    let x := execute (Adaptive.withOracles base f) ask fuel time
    let y := execute (Adaptive.withOracles base g) ask fuel time
    selected x = xs ++ i::ys → unchanged x.tape y.tape {} xs →
    process x.tape xs = process y.tape xs ∧ ∃ zs, selected y = xs ++ i::zs := by
  intro x y h safe
  have e : identity y = identity x := rfl
  unfold selected at h ⊢
  rw [e]
  split at h
  · cases xs <;> simp at h
  · rename_i good
    rw [if_neg good]
    exact replayPolicy x.tape y.tape rfl ask fuel {} xs i ys h safe
#print axioms reached
end Audit.Finite.Selection
