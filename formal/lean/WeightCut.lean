import Transaction
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive RosterLog
variable {u : Budget}

theorem position (ps : List Point) (nd : (names ps).Nodup)
    {p r : Point} {j k : Nat} (a : (p,j) ∈ ps.zipIdx) (b : (r,k) ∈ ps.zipIdx) :
    p.x = r.x ↔ j = k := by
  have hj := List.mem_zipIdx a
  have hk := List.mem_zipIdx b
  simp only [Nat.zero_add,Nat.sub_zero] at hj hk
  have ij : j < (names ps).length := by simpa [names] using hj.2.1
  have ik : k < (names ps).length := by simpa [names] using hk.2.1
  have eq : p.x = r.x ↔ (names ps)[j] = (names ps)[k] := by
    simp only [names,List.getElem_map,hj.2.2,hk.2.2]
  rw [eq]
  constructor
  · intro e
    have a := List.pairwise_iff_getElem.mp nd
    exact Nat.le_antisymm (Nat.le_of_not_lt (fun lt => a k j ik ij lt e.symm))
      (Nat.le_of_not_lt (fun lt => a j k ij ik lt e))
  · intro e; subst k; rfl

def reweight (t : Tape) (d p v : Nat) : Tape :=
  { t with weight := fun x y => if x = d ∧ y = p then v else t.weight x y }

theorem coordinate (t : Tape) (ps : List Point) (nd : (names ps).Nodup)
    (p : Point) (j v : Nat) (a : (p,j) ∈ ps.zipIdx) (random : j ≠ 1) :
    (∀ b ∈ columns t ps, addr b = .weight (t.digest (names ps)) p.x → b.index = j) ∧
    columns (reweight t (t.digest (names ps)) p.x v) ps =
      (columns t ps).map (replaceRaw j v) := by
  constructor
  · intro b hb
    obtain ⟨⟨r,k⟩,h,rfl⟩ := List.mem_map.mp hb
    simp only [addr,Address.weight.injEq,true_and]
    exact (position ps nd h a).mp
  · simp only [columns,List.map_map]
    apply List.map_congr_left
    rintro ⟨r,k⟩ h
    have e := position ps nd h a
    by_cases eq : k = j
    · subst k; simp [reweight,replaceRaw,random,e]
    · simp [reweight,replaceRaw,e,eq]
end Audit.Finite.Selection
