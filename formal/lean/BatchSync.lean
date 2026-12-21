import Selection
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive RosterLog
def tag (q : Address) (z : Comparison) : Option Nat :=
  if z.address = q then some z.target else none

theorem syncPrefix {q : Address} {xs ys as bs : List Comparison}
    (mask : xs.map (tag q) = ys.map (tag q)) (tail : Sync q as bs) :
    Sync q (xs ++ as) (ys ++ bs) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact tail
    | cons => simp at mask
  | cons x xs ih =>
    cases ys with
    | nil => simp at mask
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at mask
      apply Sync.step _ (ih mask.2)
      intro e
      have h := mask.1
      by_cases a : y.address = q
      · exact ⟨a,by simpa [tag,e,a] using h.symm⟩
      · simp [tag,e,a] at h

theorem maskFilter {X : Type} (q : Address) (xs : List X)
    (f g : X → Option Comparison)
    (h : ∀ x, (f x).map (tag q) = (g x).map (tag q)) :
    (xs.filterMap f).map (tag q) = (xs.filterMap g).map (tag q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    specialize h x
    cases a : f x <;> cases b : g x <;> simp [a,b,ih] at h ⊢ <;> assumption

def addr (a : Column) := Address.weight a.addr.1 a.addr.2

-- Changing the selected column may change targets charged to other
-- columns. Their *positions* are preserved by the outer Option.
theorem affineMask (t : Tape) (cs : List Column) (f : Column → Nat) (rhs value j : Nat)
    (q : Address) (uniq : ∀ a ∈ cs, addr a = q → a.index = j)
    (hf : ∀ a, f (replaceRaw j value a) = f a) :
    (affine t cs f rhs).map (tag q) =
    (affine t (cs.map (replaceRaw j value)) f rhs).map (tag q) := by
  have idx (a : Column) : (replaceRaw j value a).index = a.index := rfl
  have pair (a : Column) : (replaceRaw j value a).addr = a.addr := rfl
  cases e : cs.find? (fun a => a.index != 1 && f a % t.n != 0) with
  | none => simp [affine,List.find?_map,Function.comp_def,idx,hf,e]
  | some a =>
    by_cases eq : addr a = q
    · have pos := uniq a (List.mem_of_find?_eq_some e) eq
      subst j
      rw [pivotFixed t cs f rhs value a e hf]
      cases affine t cs f rhs <;> rfl
    · unfold addr at eq
      simp [affine,List.find?_map,Function.comp_def,idx,hf,e,tag,pair,eq]

theorem rosterMask (t : Tape) (cs : List Column) (h : Book) (s value j : Nat)
    (q : Address) (uniq : ∀ a ∈ cs, addr a = q → a.index = j) :
    (tests t cs h s).map (tag q) =
    (tests t (cs.map (replaceRaw j value)) h s).map (tag q) := by
  have sameK (i : Nat) : memberK (cs.map (replaceRaw j value)) i = memberK cs i := by
    simp [memberK,List.any_map,Function.comp_def,replaceRaw]
  simp only [tests,List.map_append]
  have app {a b c d : List (Option Nat)} (h : a = b) (k : c = d) : a ++ c = b ++ d := by rw [h,k]
  refine app (app (app ?_ ?_) ?_) ?_
  · apply maskFilter
    intro x
    exact affineMask _ _ _ _ _ _ _ uniq (fun _ => rfl)
  · apply maskFilter
    intro x
    simp only [first,sameK]
    exact affineMask _ _ _ _ _ _ _ uniq (fun _ => rfl)
  · rw [List.map_flatMap,List.map_flatMap,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro w _
    apply maskFilter
    intro x
    simp only [second,sameK]
    split
    · exact affineMask _ _ _ _ _ _ _ uniq (fun _ => rfl)
    · rfl
  · simp only [third,productsFixed]
    cases (List.range s).mapM (product t.n h.hist cs) with
    | none => rfl
    | some hs =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      have aux (a : Option Comparison) : a.toList.map (tag q) = (a.map (tag q)).toList := by cases a <;> rfl
      rw [aux,aux]
      exact congrArg Option.toList (affineMask _ _ _ _ _ _ _ uniq (fun _ => rfl))
end Audit.Finite.Selection
