import Delivery
namespace Audit.Finite.Rows.Sessions
open Audit.Concrete RosterProof RosterLog
variable {u : Budget}
set_option maxHeartbeats 2000000

-- The winning request is refused when its roster names and message were
-- already signed. The challenge key holds the aggregate point instead of
-- the names. Without key reuse the aggregate determines the names, so no
-- delivered share has the winning challenge key.

theorem bindingSent (t s U V Q m) : (binding t s U V Q m).1.sent = s.sent := by
  simp only [binding,challenge]
  split
  · rfl
  · split <;> rfl

theorem chalSent (t s R Q m) : (challenge t s R Q m).1.sent = s.sent := by
  simp only [challenge]; split <;> rfl

theorem rosterSent (t s ps) : (roster t s ps).1.sent = s.sent := by
  simp only [roster]; split <;> rfl

theorem rosterKeeps (t : Tape) (s : Ledger) (ps : List Point) (k : LKey) (r : Roster)
    (hit : s.lists k = some r) : (roster t s ps).1.lists k = some r := by
  simp only [roster]
  split
  · exact hit
  · rename_i miss
    by_cases e : k = names ps
    · subst e; rw [miss] at hit; contradiction
    · simpa [put,e] using hit

theorem sentEffect (t : Tape) (st : DriverState) (i : Input u) (k : LKey) (m : Msg)
    (sent : st.db.sent k m = true) : (answer t st i).ledger.sent k m = true := by
  let P := fun z : Result => z.ledger.sent k m = true
  change P (answer t st i)
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals simp only [P,bindingSent,chalSent,rosterSent,put]
  all_goals repeat' split
  all_goals first | exact sent | rfl |
    (rename_i e; subst e; simp only [put]; split <;> first | rfl | exact sent)

theorem keeps (t : Tape) (s : DriverState) (i : Input u) (k : LKey) (r : Roster) (m : Msg)
    (hit : s.db.lists k = some r) (sent : s.db.sent k m = true) :
    (stepRequest t s i).db.lists k = some r ∧ (stepRequest t s i).db.sent k m = true := by
  unfold stepRequest
  split
  · refine ⟨?_,sentEffect t s i k m sent⟩
    simp only [update,Selection.listEffect]
    split
    · exact rosterKeeps t s.db i.arg.ps k r hit
    · exact hit
  · exact ⟨hit,sent⟩

theorem keepsAll (t : Tape) (xs ys : List (Input u)) (k : LKey) (r : Roster) (m : Msg)
    (hit : (process t xs).db.lists k = some r) (sent : (process t xs).db.sent k m = true) :
    (process t (xs ++ ys)).db.lists k = some r ∧ (process t (xs ++ ys)).db.sent k m = true := by
  induction ys generalizing xs with
  | nil => rw [List.append_nil]; exact ⟨hit,sent⟩
  | cons i ys ih =>
    have step : process t (xs ++ [i]) = stepRequest t (process t xs) i := by
      simp [process,List.foldl_append]
    have next := keeps t (process t xs) i k r m hit sent
    rw [← step] at next
    have all := ih (xs ++ [i]) next.1 next.2
    rwa [List.append_assoc,List.singleton_append] at all

theorem stopped (t : Tape) (xs ys : List (Input u))
    (stop : (process t xs).count.x.out ≠ 0) : process t (xs ++ ys) = process t xs := by
  induction ys generalizing xs with
  | nil => rw [List.append_nil]
  | cons i ys ih =>
    have step : process t (xs ++ [i]) = process t xs := by
      have one : process t (xs ++ [i]) = stepRequest t (process t xs) i := by
        simp [process,List.foldl_append]
      rw [one,stepRequest,if_neg stop]
    have all := ih (xs ++ [i]) (by rw [step]; exact stop)
    rw [List.append_assoc,List.singleton_append,step] at all
    exact all

theorem shareSent (t : Tape) (s : DriverState) (i : Input u)
    (share : (answer t s i).tag = .share) :
    (answer t s i).ledger.sent (names i.arg.ps) i.arg.m = true := by
  revert share
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals intro e; try contradiction
  simp [put]

theorem winUnsent (t : Tape) (s : DriverState) (i : Input u)
    (won : (answer t s i).tag = .outWin) :
    s.db.sent (names i.arg.ps) i.arg.m = false ∧ (update s i (answer t s i)).count.x.out ≠ 0 := by
  revert won
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals intro e; try contradiction
  all_goals rename_i no _
  all_goals simp [rosterSent] at no
  exact ⟨no.2,by simp [update,advance,event,transition]⟩

def OneName (s : DriverState) :=
  ∀ k₁ k₂ r₁ r₂, s.db.lists k₁ = some r₁ → s.db.lists k₂ = some r₂ →
    r₁.Q ≠ 0 → r₁.Q = r₂.Q → k₁ = k₂

theorem oneStep (t : Tape) (s : DriverState) (i : Input u) (h : Book)
    (old : OneName s) (cached : Cached s h) (live : s.count.x.out = 0)
    (nr : fresh t s i (answer t s i) → (roster t s.db i.arg.ps).2.1.Q ∉ h.keys) :
    OneName (stepRequest t s i) := by
  have entry (k r) (eq : (stepRequest t s i).db.lists k = some r) (nz : r.Q ≠ 0) :
      s.db.lists k = some r ∨
        (k = names i.arg.ps ∧ r = (roster t s.db i.arg.ps).2.1 ∧ fresh t s i (answer t s i)) := by
    simp only [stepRequest,if_pos live,update,Selection.listEffect] at eq
    split at eq
    · rename_i add
      by_cases key : k = names i.arg.ps
      · subst k
        cases e : s.db.lists (names i.arg.ps) with
        | some l => exact Or.inl (by simpa [roster,e] using eq)
        | none =>
          have rr : (roster t s.db i.arg.ps).2.1 = r := by simpa [roster,e,put] using eq
          have el : eligible t i.arg.ps := by
            cases g : eligible t i.arg.ps
            · rw [← rr] at nz; simp [roster,e,g] at nz
            rfl
          exact Or.inr ⟨rfl,rr.symm,by simp [fresh,add,el,e]⟩
      · exact Or.inl (by cases e : s.db.lists (names i.arg.ps) <;> simpa [roster,e,put,key] using eq)
    · exact Or.inl eq
  intro k₁ k₂ r₁ r₂ e₁ e₂ nz same
  have nz₂ : r₂.Q ≠ 0 := same ▸ nz
  rcases entry k₁ r₁ e₁ nz with o₁|⟨n₁,v₁,f₁⟩ <;> rcases entry k₂ r₂ e₂ nz₂ with o₂|⟨n₂,v₂,f₂⟩
  · exact old k₁ k₂ r₁ r₂ o₁ o₂ nz same
  · have seen := (cached k₁ r₁ o₁ nz).1
    rw [same,v₂] at seen
    exact False.elim (nr f₂ seen)
  · have seen := (cached k₂ r₂ o₂ nz₂).1
    rw [← same,v₁] at seen
    exact False.elim (nr f₁ seen)
  · rw [n₁,n₂]

theorem oneName (x : Path u) (nr : NoReuse x) (xs ys : List (Input u))
    (part : selected x = xs ++ ys) : OneName (process x.tape xs) := by
  obtain ⟨zs,rfl⟩ : ∃ zs, xs = zs.reverse := ⟨xs.reverse,by simp⟩
  induction zs generalizing ys with
  | nil => intro k₁ k₂ r₁ r₂ e; contradiction
  | cons i zs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at part
    have old := ih (i::ys) part
    have step : process x.tape (zs.reverse ++ [i]) =
        stepRequest x.tape (process x.tape zs.reverse) i := by simp [process,List.foldl_append]
    rw [List.reverse_cons,step]
    by_cases live : (process x.tape zs.reverse).count.x.out = 0
    · exact oneStep _ _ _ _ old (cache x nr _ _ part) live (nr _ _ _ part live)
    · rw [stepRequest,if_neg live]; exact old

theorem deliveryKey (x : Path u) (nr : NoReuse x) (key : CKey) (r : Roster)
    (out : Output x key r) (j : Nat) (w : Challenge.Prior) (r' : Roster)
    (del : Delivery x j w r') : w.key ≠ key := by
  obtain ⟨xs,ys,i,part,live,won,hr,hkey⟩ := out
  obtain ⟨xd,yd,d,partD,liveD,tag,_,hw,_⟩ := del
  intro same
  subst hw hkey hr
  have qEq : (shareRoster x.tape (process x.tape xd) d).Q =
      (roster x.tape (process x.tape xs).db i.arg.ps).2.1.Q := congrArg (fun k => k.2.1) same
  have mEq : d.arg.m = i.arg.m := congrArg (fun k => k.2.2) same
  have stepD : process x.tape (xd++[d]) = stepRequest x.tape (process x.tape xd) d := by
    simp [process,List.foldl_append]
  have stepO : process x.tape (xs++[i]) = stepRequest x.tape (process x.tape xs) i := by
    simp [process,List.foldl_append]
  have hitD : (process x.tape (xd++[d])).db.lists (names d.arg.ps) =
      some (shareRoster x.tape (process x.tape xd) d) := by
    rw [stepD,stepRequest,if_pos liveD]
    simp only [update,Selection.listEffect,tag,addsList,transition,if_true,shareRoster]
    cases e : (process x.tape xd).db.lists (names d.arg.ps) <;> simp [roster,e,put]
  have sentD : (process x.tape (xd++[d])).db.sent (names d.arg.ps) d.arg.m = true := by
    rw [stepD,stepRequest,if_pos liveD]; exact shareSent _ _ _ tag
  have hitO : (process x.tape (xs++[i])).db.lists (names i.arg.ps) =
      some (roster x.tape (process x.tape xs).db i.arg.ps).2.1 := by
    rw [stepO,stepRequest,if_pos live]
    simp only [update,Selection.listEffect,won,addsList,transition,if_true]
    cases e : (process x.tape xs).db.lists (names i.arg.ps) <;> simp [roster,e,put]
  obtain ⟨unsent,stop⟩ := winUnsent _ _ _ won
  have halted : (process x.tape (xs++[i])).count.x.out ≠ 0 := by
    rw [stepO,stepRequest,if_pos live]; exact stop
  rw [part] at partD
  rcases List.append_eq_append_iff.mp partD with ⟨a,ea,eb⟩|⟨c,ec,ed⟩
  · -- the delivery is at or after the winning request
    cases a with
    | nil =>
      rw [List.append_nil] at ea; subst ea
      rw [List.nil_append] at eb
      obtain ⟨rfl,_⟩ := List.cons.inj eb
      rw [won] at tag; contradiction
    | cons b a =>
      obtain ⟨rfl,_⟩ := List.cons.inj eb
      have frozen := stopped x.tape (xs++[i]) a halted
      rw [List.append_assoc,List.singleton_append,← ea] at frozen
      rw [frozen] at liveD
      exact halted liveD
  · -- the delivery precedes the winning request
    cases c with
    | nil =>
      rw [List.append_nil] at ec; subst ec
      rw [List.nil_append] at ed
      obtain ⟨rfl,_⟩ := List.cons.inj ed
      rw [won] at tag; contradiction
    | cons b c =>
      obtain ⟨rfl,_⟩ := List.cons.inj ed
      have split : xs = (xd++[d])++c := by rw [ec,List.append_assoc,List.singleton_append]
      have kept := keepsAll x.tape (xd++[d]) c _ _ _ hitD sentD
      rw [← split] at kept
      have after := keeps x.tape (process x.tape xs) i _ _ _ kept.1 kept.2
      rw [← stepO] at after
      have whole : selected x = (xs++[i])++ys := by simp [part]
      have nz := (shareInfo _ _ _ tag).1
      have name := oneName x nr _ _ whole _ _ _ _ after.1 hitO nz qEq
      rw [name,mEq,unsent] at kept
      exact Bool.noConfusion kept.2

#print axioms deliveryKey
end Audit.Finite.Rows.Sessions
