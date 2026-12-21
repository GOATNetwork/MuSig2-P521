import ActiveColumn
namespace Audit.Finite.Rows.Sessions
open Audit.Concrete RosterProof
variable {u : Budget}
set_option maxHeartbeats 2000000

def shareRoster (t : Tape) (s : DriverState) (i : Input u) :=
  (roster t s.db i.arg.ps).2.1

def sharePrior (t : Tape) (s : DriverState) (i : Input u) : Challenge.Prior :=
  let a := roster t s.db i.arg.ps
  let z := (binding t a.1 i.arg.U i.arg.V a.2.1.Q i.arg.m).2.1
  ⟨(z.R,a.2.1.Q,i.arg.m),z.b,z.c⟩

theorem shareInfo (t : Tape) (s : DriverState) (i : Input u)
    (share : (answer t s i).tag = .share) :
    (shareRoster t s i).Q ≠ 0 ∧
    (answer t s i).ledger.F (s.count.x.delivered+1) 1 =
      (shareRoster t s i).alpha*(sharePrior t s i).c%t.n := by
  revert share
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals intro e; try contradiction
  rename_i no _
  simp at no
  exact ⟨no.1.1.2,by simp [put,shareRoster,sharePrior]⟩

def Delivery (x : Path u) (j : Nat) (w : Challenge.Prior) (r : Roster) :=
  ∃ (xs ys : List (Input u)) (i : Input u),
    let s := process x.tape xs
    selected x = xs ++ i::ys ∧ s.count.x.out = 0 ∧ (answer x.tape s i).tag = .share ∧
    i.arg.k = j+1 ∧ w = sharePrior x.tape s i ∧ r = shareRoster x.tape s i

theorem originRow (t : Tape) (xs : List (Input u)) (a : Nat)
    (pa : 0 < a) (la : a ≤ (process t xs).count.x.delivered) :
    ∃ (pre post : List (Input u)) (i : Input u),
      let s := process t pre
      xs = pre ++ i::post ∧ s.count.x.out = 0 ∧ (answer t s i).tag = .share ∧
      (annotate t xs).2 a = i.arg.k ∧
      (process t xs).db.F a = (answer t s i).ledger.F (s.count.x.delivered+1) := by
  obtain ⟨zs,rfl⟩ : ∃ zs, xs = zs.reverse := ⟨xs.reverse,by simp⟩
  induction zs with
  | nil => change a ≤ 0 at la; omega
  | cons i zs ih =>
    let s := process t zs.reverse
    let z := answer t s i
    have sn : process t (zs.reverse ++ [i]) = stepRequest t s i := by
      simp [s,process,List.foldl_append]
    have ann : (annotate t (zs.reverse ++ [i])).2 =
        if s.count.x.out = 0 then assign s i.arg.k z.tag (annotate t zs.reverse).2
        else (annotate t zs.reverse).2 := by
      have eq := (annotation t zs.reverse).1
      simp only [annotate,List.foldl_append,List.foldl_cons,List.foldl_nil] at eq ⊢
      rw [eq]
    rw [List.reverse_cons,sn] at la ⊢
    rw [ann]
    have countStep : (stepRequest t s i).count.x.delivered =
        if s.count.x.out = 0 ∧ z.tag = .share then s.count.x.delivered+1 else s.count.x.delivered := by
      unfold stepRequest
      split
      · rename_i live
        simp only [live,true_and,update,advance,event]
        unfold z; cases (answer t s i).tag <;> simp [transition]
      · rename_i stop; simp [stop]
    rw [countStep] at la
    by_cases old : a ≤ s.count.x.delivered
    · obtain ⟨pre,post,k,part,live,tag,ak,row⟩ := ih old
      refine ⟨pre,post++[i],k,by rw [part,List.append_assoc]; rfl,live,tag,?_,?_⟩
      · simp [assign,put,show a ≠ s.count.x.delivered+1 by omega,ak]
        repeat' split
        all_goals simpa only [put,if_neg (show a ≠ s.count.x.delivered+1 by omega)] using ak
      · unfold stepRequest
        split
        · exact ((writesF t s i).1 a old).trans row
        exact row
    split at la
    · rename_i cond
      obtain ⟨live,tag⟩ := cond
      have eq : a = s.count.x.delivered+1 := by omega
      refine ⟨zs.reverse,[],i,rfl,live,tag,?_,?_⟩
      · simp [live,assign,tag,put,eq]
      · rw [stepRequest,if_pos live,eq]; rfl
    omega

theorem deliveredAt (x : Path u) (j : Nat) (k : Nat) (hk : k < count x)
    (slotEq : slot x k = j) :
    ∃ w r, Delivery x j w r ∧ r.alpha*w.c%x.tape.n = weight x j := by
  obtain ⟨xs,ys,i,part,live,tag,ak,row⟩ :=
    originRow x.tape (selected x) (k+1) (by omega) hk
  have pos := ((annotation x.tape (selected x)).2.past (k+1) (by omega) hk).1
  have session : i.arg.k = j+1 := by unfold slot at slotEq; omega
  refine ⟨_,_,⟨xs,ys,i,part,live,tag,session,rfl,rfl⟩,?_⟩
  rw [← slotEq,delivered x k hk]
  exact (shareInfo _ _ _ tag).2.symm.trans (congrFun row.symm 1)

theorem deliveryFind (x : Path u) (nr : NoReuse x) (j : Nat) (w : Challenge.Prior)
    (r : Roster) (del : Delivery x j w r) :
    ∃ l, find (book x.tape (selected x)) w.key.2.1 = some l ∧ l.l = r := by
  obtain ⟨xs,ys,i,part,live,tag,_,hw,hr⟩ := del
  have part' : selected x = (xs++[i])++ys := by simp [part]
  have cached := cache x nr _ _ part'
  have nz := (shareInfo _ _ _ tag).1
  subst w r
  have hit : (process x.tape (xs++[i])).db.lists (names i.arg.ps) =
      some (roster x.tape (process x.tape xs).db i.arg.ps).2.1 := by
    have step : process x.tape (xs++[i]) = stepRequest x.tape (process x.tape xs) i := by
      simp [process,List.foldl_append]
    rw [step,stepRequest,if_pos live]
    simp only [update,Selection.listEffect,tag,addsList,transition,if_true]
    cases e : (process x.tape xs).db.lists (names i.arg.ps) <;> simp [roster,e,put]
  obtain ⟨seen,l,e,hl⟩ := cached _ _ hit nz
  exact ⟨l,(persistsKey x nr _ _ part' _ seen).trans e,hl⟩

#print axioms deliveredAt
#print axioms deliveryFind
end Audit.Finite.Rows.Sessions
