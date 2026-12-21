import ChallengeOrigin
import Selection
namespace Audit.Finite.Rows.Sessions
open Audit.Concrete Adaptive
variable {u : Budget}
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

theorem tableBound (ks : List Address) (f : Table Address)
    (hf : f ∈ tables alphabet ks) (key : CKey) : f (.challenge key) < 2^256 := by
  induction ks generalizing f with
  | nil =>
    simp only [tables,List.mem_singleton] at hf
    subst f; change 0 < 2^256; decide
  | cons a ks ih =>
    obtain ⟨v,hv,m⟩ := List.mem_flatMap.mp hf
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
    unfold put
    split
    · rename_i eq; subst a; exact List.mem_range.mp hv
    exact ih _ ht

theorem rawBound {A W C : Type} {g : Games A W} {a : A} (m : Selection.Model g a C)
    (w : W) (hw : w ∈ g.xs) (key : CKey) :
    (g.run a w).tape.challenge key < 2^256 := by
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp (m.law.mem_iff.mpr hw)
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  rw [m.simulation]
  rw [m.alphabetOK] at ht
  exact tableBound _ _ ht key

theorem origin (x : Path u) (q : CKey) (v : Vec)
    (hit : (replay x).db.first q = some v) :
    ∃ (xs ys : List (Input u)) (i : Input u),
      selected x = xs ++ i::ys ∧ (process x.tape xs).count.x.out = 0 ∧
      (Challenge.before x xs i).2 = true ∧
      (Challenge.before x xs i).1.key = q ∧ (Challenge.before x xs i).1.nonce = v := by
  unfold replay at hit
  generalize selected x = all at hit ⊢
  obtain ⟨zs,rfl⟩ : ∃ zs, all = zs.reverse := ⟨all.reverse,by simp⟩
  induction zs with
  | nil => contradiction
  | cons i zs ih =>
    rw [List.reverse_cons] at hit ⊢
    have sn : process x.tape (zs.reverse ++ [i]) =
        stepRequest x.tape (process x.tape zs.reverse) i := by simp [process,List.foldl_append]
    rw [sn] at hit
    by_cases old : (process x.tape zs.reverse).db.first q = some v
    · obtain ⟨xs,ys,j,part,rest⟩ := ih old
      exact ⟨xs,ys++[i],j,by rw [part,List.append_assoc]; rfl,rest⟩
    unfold stepRequest at hit
    split at hit
    · rename_i live
      have h := originStep x.tape (process x.tape zs.reverse) i
        (Challenge.replayHistory x.tape zs.reverse {} {}) q v hit
      exact ⟨zs.reverse,[],i,rfl,live,h.resolve_left old⟩
    contradiction

theorem recorded (t s R Q m) :
    (challenge t s R Q m).1.first (R.x,Q,m) = some (challenge t s R Q m).2.2 ∧
    (challenge t s R Q m).2.1 = t.challenge (R.x,Q,m) := by
  cases e : s.first (R.x,Q,m) <;> simp [challenge,e,put]

def FinalRow (u : Budget) (t : Tape) (s : DriverState) (q : CKey) (v : Vec) (l : Roster) :=
  s.db.first q = some v ∧ l.Q = q.2.1 ∧
  ∀ j, 0 < j → j ≤ u.d → s.db.F (s.count.x.delivered+1) j =
    (v j + t.challenge q*l.v j)%t.n

theorem winningUpdate (t : Tape) (s : DriverState) (i : Input u)
    (win : (update s i (answer t s i)).win = true) :
    ∃ v, FinalRow u t (update s i (answer t s i))
      (i.arg.U.x,(roster t s.db i.arg.ps).2.1.Q,i.arg.m) v (roster t s.db i.arg.ps).2.1 := by
  have z : (answer t s i).tag = .outWin := eq_of_beq win
  clear win
  revert z
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals intro z
  all_goals try contradiction
  all_goals
    let r := roster t s.db i.arg.ps
    let q := (i.arg.U.x,r.2.1.Q,i.arg.m)
    let result := challenge t r.1 i.arg.U r.2.1.Q i.arg.m
    have h := recorded t r.1 i.arg.U r.2.1.Q i.arg.m
    refine ⟨result.2.2,h.1,rfl,?_⟩
    intro j _ le
    have ne : j ≠ u.p := by unfold Budget.p; omega
    simp only [update,advance,event,transition,put,if_true,if_neg ne]
    change (result.2.2 j + result.2.1*r.2.1.v j)%t.n = _
    unfold result; rw [h.2]

def Output (x : Path u) (key : CKey) (l : Roster) :=
  ∃ (xs ys : List (Input u)) (i : Input u),
    let st := process x.tape xs
    selected x = xs ++ i::ys ∧ st.count.x.out = 0 ∧
    (answer x.tape st i).tag = .outWin ∧
    l = (roster x.tape st.db i.arg.ps).2.1 ∧ key = (i.arg.U.x,l.Q,i.arg.m)

theorem winner (x : Path u) (win : (replay x).win = true) :
    ∃ q v l, Output x q l ∧ FinalRow u x.tape (replay x) q v l := by
  unfold replay Output at *
  generalize selected x = all at win ⊢
  obtain ⟨zs,rfl⟩ : ∃ zs, all = zs.reverse := ⟨all.reverse,by simp⟩
  induction zs with
  | nil => contradiction
  | cons i zs ih =>
    rw [List.reverse_cons] at win ⊢
    have sn : process x.tape (zs.reverse ++ [i]) =
        stepRequest x.tape (process x.tape zs.reverse) i := by simp [process,List.foldl_append]
    rw [sn] at win ⊢
    unfold stepRequest at win ⊢
    split
    · rename_i live
      rw [if_pos live] at win
      obtain ⟨v,read⟩ := winningUpdate _ _ _ win
      exact ⟨_,v,_,⟨zs.reverse,[],i,rfl,live,eq_of_beq win,rfl,rfl⟩,read⟩
    · rename_i stopped
      rw [if_neg stopped] at win
      obtain ⟨q,v,l,⟨xs,ys,j,part,rest⟩,read⟩ := ih win
      exact ⟨q,v,l,⟨xs,ys++[i],j,by rw [part,List.append_assoc]; rfl,rest⟩,read⟩

#print axioms winner
#print axioms origin
#print axioms rawBound
end Audit.Finite.Rows.Sessions
