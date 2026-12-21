import ReplayCuts
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive
variable {u : Budget}

def checks (k : Kind) : state k → List Comparison :=
  match k with
  | .digest => fun h => h.checks
  | .roster => fun h => h.checks
  | .binding => fun h => h.checks
  | .challenge => fun h => h.checks

def advanceBook (k : Kind) (t : Tape) (st : DriverState) (i : Input u) :
    state k → state k :=
  let z := answer t st i
  match k with
  | .digest => fun h => record t st i z.tag h
  | .roster => fun h => RosterLog.observe t st i z h
  | .binding => fun h => Binding.observe t st i z h
  | .challenge => fun h => Challenge.observe t st i z h

theorem snoc (k : Kind) (t : Tape) (xs : List (Input u)) (i : Input u) :
    prior k t (xs ++ [i]) =
      if (process t xs).count.x.out = 0 then
        advanceBook k t (process t xs) i (prior k t xs) else prior k t xs := by
  cases k <;> simp only [prior,digestCut,RosterLog.cut,Binding.cut,Challenge.cut,
    collect,RosterLog.replayBook,Binding.replayBook,Challenge.replayHistory,advanceBook,process]

def emits (k : Kind) (t : Tape) (st : DriverState) (i : Input u) (h : state k) :=
  (post k t st i h).drop (checks k h).length

def Hit (q : Address) (ls : List Comparison) := ∃ z ∈ ls, z.address = q

theorem monoPost (k : Kind) (t : Tape) (st : DriverState) (i : Input u) (h : state k) :
    checks k h <+: post k t st i h := by
  cases k <;> simp only [checks,post,record,Binding.observe,Challenge.observe,RosterLog.observe]
  all_goals repeat' first | exact List.prefix_refl _ | exact List.prefix_append _ _ |
      rw [Binding.snapshot] | split | unfold Binding.remember | unfold Binding.register

theorem lastAux (x : Path u) (k : Kind) (q : Address) (xs ys : List (Input u))
    (part : selected x = xs ++ ys)
    (hit : Hit q ((Provenance.rows k x).drop (checks k (prior k x.tape xs)).length)) :
    ∃ pre i tail, selected x = pre ++ i::tail ∧ (process x.tape pre).count.x.out = 0 ∧
      Hit q (emits k x.tape (process x.tape pre) i (prior k x.tape pre)) ∧
      ¬ Hit q ((Provenance.rows k x).drop (afterRequest k x.tape pre i).length) := by
  induction ys generalizing xs with
  | nil =>
    rw [List.append_nil] at part
    subst xs
    have eq : checks k (prior k x.tape (selected x)) = Provenance.rows k x := by
      cases k <;> rfl
    simp [eq,Hit] at hit
  | cons i ys ih =>
    have splitAt : selected x = (xs ++ [i]) ++ ys := by simpa using part
    by_cases live : (process x.tape xs).count.x.out = 0
    · have eq : checks k (prior k x.tape (xs ++ [i])) = afterRequest k x.tape xs i := by
        rw [snoc,if_pos live]
        cases k <;> rfl
      by_cases later : Hit q ((Provenance.rows k x).drop (afterRequest k x.tape xs i).length)
      · exact ih _ splitAt (by rwa [eq])
      refine ⟨xs,i,ys,part,live,?_,later⟩
      obtain ⟨zs,hz⟩ := prefixRows x k xs ys i part live
      rw [← hz,List.drop_left] at later
      have le := (monoPost k x.tape (process x.tape xs) i (prior k x.tape xs)).length_le
      unfold afterRequest at hz
      rw [← hz,List.drop_append_of_le_length le] at hit
      obtain ⟨z,hz',e⟩ := hit
      exact ⟨z,(List.mem_append.mp hz').resolve_right (fun a => later ⟨z,a,e⟩),e⟩
    · exact ih _ splitAt (by rwa [snoc,if_neg live])

theorem lastCharge (x : Path u) (k : Kind) (q : Address) (hit : Hit q (Provenance.rows k x)) :
    ∃ pre i tail, selected x = pre ++ i::tail ∧ (process x.tape pre).count.x.out = 0 ∧
      Hit q (emits k x.tape (process x.tape pre) i (prior k x.tape pre)) ∧
      ¬ Hit q ((Provenance.rows k x).drop (afterRequest k x.tape pre i).length) := by
  apply lastAux x k q [] (selected x) rfl
  have eq : checks k (prior k x.tape ([] : List (Input u))) = [] := by cases k <;> rfl
  simpa [eq] using hit
#print axioms lastCharge
end Audit.Finite.Selection
