import RosterKeys
import DigestLocal
import Registration
import WinningRead
namespace Audit.Finite.Rows.RosterProof
open Audit.Concrete RosterLog
variable {u : Budget}
set_option maxHeartbeats 2000000

def find (h : Book) (Q : Nat) := h.hist.lists.find? (fun l => l.l.Q == Q)
def Visible (h : Book) (r : Roster) :=
  r.Q ∈ h.keys ∧ ∃ l, find h r.Q = some l ∧ l.l = r

theorem registered (t : Tape) (s : DriverState) (i : Input u) (h : Book)
    (init : fresh t s i (answer t s i)) :
    Visible (observe t s i (answer t s i) h) (roster t s.db i.arg.ps).2.1 := by
  have add := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp init).1).1
  have elig := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp init).1).2
  have miss := (Bool.and_eq_true_iff.mp init).2
  constructor
  · simp [observe,init]
  · refine ⟨⟨(roster t s.db i.arg.ps).2.1,
      i.arg.ps.map (fun p => if p.x == t.Y 1 then unit 1 else p.v)⟩,?_,rfl⟩
    simp only [find,observe,Challenge.observe,Challenge.prepare,Challenge.register,
      add,elig,miss,and_self,if_true]
    split <;> simp

theorem frozen (t : Tape) (s : DriverState) (i : Input u) (h : Book)
    (nr : fresh t s i (answer t s i) → (roster t s.db i.arg.ps).2.1.Q ∉ h.keys)
    (Q : Nat) (seen : Q ∈ h.keys) :
    Q ∈ (observe t s i (answer t s i) h).keys ∧
    find (observe t s i (answer t s i) h) Q = find h Q := by
  constructor
  · simp [observe,seen]
  · let z := answer t s i
    have reg : (Challenge.register t s i z.tag h.hist).lists.find? (fun l => l.l.Q == Q) =
        find h Q := by
      unfold Challenge.register; dsimp only
      split
      · rename_i cond
        have init : fresh t s i z := by simp [fresh,cond.1,cond.2.1,cond.2.2]
        have ne : (roster t s.db i.arg.ps).2.1.Q ≠ Q := fun e => nr init (e.symm ▸ seen)
        simp [ne,find]
      rfl
    simp only [find,observe,Challenge.observe,Challenge.prepare]
    split <;> exact reg

def Cached (s : DriverState) (h : Book) :=
  ∀ k r, s.db.lists k = some r → r.Q ≠ 0 → Visible h r

theorem cacheStep (t : Tape) (s : DriverState) (i : Input u) (h : Book)
    (old : Cached s h) (live : s.count.x.out = 0)
    (nr : fresh t s i (answer t s i) → (roster t s.db i.arg.ps).2.1.Q ∉ h.keys) :
    Cached (stepRequest t s i) (observe t s i (answer t s i) h) := by
  intro k r eq nz
  have prev (hit : s.db.lists k = some r) :
      Visible (observe t s i (answer t s i) h) r := by
    obtain ⟨seen,l,atQ,el⟩ := old k r hit nz
    obtain ⟨seen',same⟩ := frozen t s i h nr _ seen
    exact ⟨seen',l,same.trans atQ,el⟩
  simp only [stepRequest,if_pos live,update,Selection.listEffect] at eq
  split at eq
  · rename_i add
    by_cases key : k = names i.arg.ps
    · subst k
      cases e : s.db.lists (names i.arg.ps) with
      | some l => exact prev (by simpa [roster,e] using eq)
      | none =>
        have rr : (roster t s.db i.arg.ps).2.1 = r := by
          simpa [roster,e,put] using eq
        have el : eligible t i.arg.ps := by
          cases g : eligible t i.arg.ps
          · rw [← rr] at nz; simp [roster,e,g] at nz
          rfl
        rw [← rr]
        exact registered t s i h (by simp [fresh,add,el,e])
    · apply prev
      cases e : s.db.lists (names i.arg.ps) <;> simpa [roster,e,put,key] using eq
  exact prev eq

theorem snoc (t : Tape) (xs : List (Input u)) (i : Input u) :
    let s := process t xs
    let h := book t xs
    book t (xs ++ [i]) = if s.count.x.out = 0 then observe t s i (answer t s i) h else h := by
  unfold book
  rw [cut]; rfl

theorem cache (x : Path u) (nr : NoReuse x) (xs ys : List (Input u))
    (part : selected x = xs ++ ys) :
    Cached (process x.tape xs) (book x.tape xs) := by
  obtain ⟨zs,rfl⟩ : ∃ zs, xs = zs.reverse := ⟨xs.reverse,by simp⟩
  induction zs generalizing ys with
  | nil => intro k r eq; contradiction
  | cons i zs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at part
    have old := ih (i::ys) part
    have step : process x.tape (zs.reverse ++ [i]) =
        stepRequest x.tape (process x.tape zs.reverse) i := by simp [process,List.foldl_append]
    rw [List.reverse_cons,step,snoc]
    split
    · rename_i live; exact cacheStep _ _ _ _ old live (nr _ _ _ part live)
    · rename_i stop; rw [stepRequest,if_neg stop]; exact old

theorem persistsKey (x : Path u) (nr : NoReuse x) (xs ys : List (Input u))
    (part : selected x = xs ++ ys) (Q : Nat) (seen : Q ∈ (book x.tape xs).keys) :
    find (book x.tape (selected x)) Q = find (book x.tape xs) Q := by
  induction ys generalizing xs with
  | nil => rw [List.append_nil] at part; rw [part]
  | cons i ys ih =>
    have next : selected x = (xs++[i])++ys := by simp [part]
    have pair : Q ∈ (book x.tape (xs++[i])).keys ∧
        find (book x.tape (xs++[i])) Q = find (book x.tape xs) Q := by
      rw [snoc]
      split
      · rename_i live; exact frozen _ _ _ _ (nr xs _ i part live) Q seen
      exact ⟨seen,rfl⟩
    exact (ih _ next pair.1).trans pair.2

theorem outputNonzero (t : Tape) (s : DriverState) (i : Input u)
    (won : (answer t s i).tag = .outWin) : (roster t s.db i.arg.ps).2.1.Q ≠ 0 := by
  revert won
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals intro e; try contradiction
  all_goals rename_i no _
  all_goals simp at no; exact no.1.1.2

theorem outputFind (x : Path u) (nr : NoReuse x) (key : CKey) (r : Roster)
    (out : Sessions.Output x key r) :
    ∃ l, find (book x.tape (selected x)) key.2.1 = some l ∧ l.l = r := by
  obtain ⟨xs,ys,i,part,live,won,hr,hkey⟩ := out
  have part' : selected x = (xs++[i])++ys := by simp [part]
  have cached := cache x nr _ _ part'
  have nz := outputNonzero _ _ _ won
  subst key r
  have hit : (process x.tape (xs++[i])).db.lists (names i.arg.ps) =
      some (roster x.tape (process x.tape xs).db i.arg.ps).2.1 := by
    have step : process x.tape (xs++[i]) = stepRequest x.tape (process x.tape xs) i := by
      simp [process,List.foldl_append]
    rw [step,stepRequest,if_pos live]
    simp only [update,Selection.listEffect,won,addsList,transition,if_true]
    cases e : (process x.tape xs).db.lists (names i.arg.ps) <;> simp [roster,e,put]
  obtain ⟨seen,l,e,hl⟩ := cached _ _ hit nz
  exact ⟨l,(persistsKey x nr _ _ part' _ seen).trans e,hl⟩

theorem knownAt (x : Path u) (nr : NoReuse x) (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (active : (Challenge.before x xs i).2 = true) (r : Roster)
    (out : Sessions.Output x (Challenge.before x xs i).1.key r) :
    ∃ l, Challenge.known (Challenge.before x xs i).1
      (Challenge.before x xs i).1.key.2.1 = some l ∧ l.l = r := by
  let p := (Challenge.before x xs i).1
  let s := process x.tape xs
  let z := answer x.tape s i
  have act : (z.nested || Binding.direct z.tag == 1) = true :=
    (Bool.and_eq_true_iff.mp active).1
  have part' : selected x = (xs++[i])++ys := by simp [part]
  have seen : p.key.2.1 ∈ (book x.tape (xs++[i])).keys := by
    have key : p.key.2.1 = Binding.aggregate x.tape s i z.tag := by
      simp only [p,Challenge.before,Challenge.schedule,Challenge.prepare]; split <;> rfl
    rw [key,snoc,if_pos live]
    unfold z s at act; simp [observe,act,s,z]
  obtain ⟨l,hit,eq⟩ := outputFind x nr _ _ out
  rw [persistsKey x nr _ _ part' _ seen,snoc,if_pos live] at hit
  unfold find book at hit
  simp only [observe,historyEq,Challenge.observe] at hit
  exact ⟨l,hit,eq⟩

#print axioms knownAt
end Audit.Finite.Rows.RosterProof
