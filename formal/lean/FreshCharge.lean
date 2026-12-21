import LastCharge
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive RosterLog
variable {u : Budget}

def absent (st : DriverState) (k : Kind) (q : Address) : state k → Prop :=
  match k, q with
  | .digest, .digest key => fun _ => (st.db.lists key).isNone
  | .binding, .binding key => fun _ => (st.db.bindings key).isNone
  | .challenge, .challenge key => fun _ => (st.db.first key).isNone
  | .roster, .weight d _ => fun h =>
      (h.seen.digests ++ h.seen.weights).contains (d % 2^512) = false
  | _, _ => fun _ => False

def pivotOf (t : Tape) (ps : List Point) (z : Comparison) :=
  ∃ p j, (p,j) ∈ ps.zipIdx ∧ j ≠ 1 ∧ z.address = .weight (t.digest (names ps)) p.x
theorem pivot (t : Tape) (ps : List Point) (f : Column → Nat) (rhs : Nat)
    (z : Comparison) (hz : affine t (columns t ps) f rhs = some z) :
    pivotOf t ps z := by
  unfold affine at hz
  cases e : (columns t ps).find? (fun a => a.index != 1 && f a % t.n != 0) with
  | none => simp [e] at hz
  | some a =>
    have ne := List.find?_some e
    simp only [Bool.and_eq_true,bne_iff_ne] at ne
    simp [e] at hz
    subst z
    obtain ⟨⟨p,j⟩,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    have nj : j ≠ 1 := ne.1
    exact ⟨p,j,mem,nj,rfl⟩

theorem batch (t : Tape) (ps : List Point) (h : Book) (s : Nat) :
    ∀ z ∈ tests t (columns t ps) h s, pivotOf t ps z := by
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


set_option maxHeartbeats 3000000 in
theorem nestedMiss (t : Tape) (st : DriverState) (i : Input u)
    (miss : (answer t st i).nested = true) :
    let Q := Binding.aggregate t st i (answer t st i).tag
    (st.db.bindings (i.arg.U.x,i.arg.V.x,Q,i.arg.m)).isNone = true := by
  have b (s : Ledger) (Q : Nat) (e : (binding t s i.arg.U i.arg.V Q i.arg.m).2.2 = true) :
      (s.bindings (i.arg.U.x,i.arg.V.x,Q,i.arg.m)).isNone = true := by
    cases h : s.bindings (i.arg.U.x,i.arg.V.x,Q,i.arg.m) <;> simp [binding,h] at e ⊢
  have same : (roster t st.db i.arg.ps).1.bindings = st.db.bindings := by
    cases e : st.db.lists (names i.arg.ps) <;> simp [roster,e]
  revert miss
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals simp [Binding.aggregate]
  all_goals intro miss
  all_goals
    have h := b _ _ miss
    try rw [same] at h
    simpa using h

theorem emitted (k : Kind) (q : Address) (t : Tape) (st : DriverState)
    (i : Input u) (h : state k) (nd : RosterLog.fresh t st i (answer t st i) → (names i.arg.ps).Nodup)
    (hit : Hit q (emits k t st i h)) :
    Draw t st i k q ∧ absent st k q h := by
  obtain ⟨z,hz,rfl⟩ := hit
  cases k with
  | digest =>
    simp only [emits,post,checks,record] at hz
    split at hz
    · simp at hz
    · split at hz
      · rename_i cond
        rw [List.drop_left] at hz
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
        exact ⟨.digest,cond.2.2⟩
      · simp at hz
  | challenge =>
    simp only [emits,post,checks,Challenge.observe,List.drop_left] at hz
    split at hz
    · rename_i cond
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨.challenge _,((Bool.and_eq_true _ _).mp cond).2⟩
    · simp at hz
  | roster =>
    simp only [emits,post,checks,observe,List.drop_left] at hz
    split at hz
    · rename_i cond
      obtain ⟨p,j,mem,ne,eq⟩ := batch _ _ _ _ z hz
      rw [eq]
      exact ⟨.roster p j mem ne (nd cond.1) cond.1,cond.2⟩
    · simp at hz
  | binding =>
    have reg : (Binding.register t st i (answer t st i).tag h).checks = h.checks := by
      unfold Binding.register; split <;> rfl
    simp only [emits,post,checks,Binding.observe] at hz
    split at hz
    · rename_i cond
      rw [Binding.snapshot,reg,List.drop_left] at hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      have miss := ((Bool.and_eq_true _ _).mp cond).1
      exact ⟨.binding _ miss,nestedMiss t st i miss⟩
    · split at hz
      · unfold Binding.remember at hz
        split at hz <;> simp [reg] at hz
      · simp [reg] at hz

#print axioms emitted
end Audit.Finite.Selection
