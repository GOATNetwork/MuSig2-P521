import DispatchRows
namespace Audit.Finite.Rows
open Audit.Concrete
variable {u : Budget} {t : Tape}
set_option maxHeartbeats 2000000

structure Equations (t : Tape) (d : Nat) (s : DriverState) : Prop where
  ledger : LedgerValid t d s.db
  delivered : System t d s.count.x.delivered s.db.F
  final : s.win = true → Good t d (s.db.F (s.count.x.delivered+1))

theorem preserve (s : DriverState) (i : Input u) (z : Result)
    (h : Equations t u.d s)
    (same : ∀ a, a ≤ s.count.x.delivered → z.ledger.F a = s.db.F a)
    (eff : Effect t u.d s.count.x.delivered z) : Equations t u.d (update s i z) := by
  have old (a) (pa : 0 < a) (la : a ≤ s.count.x.delivered) : Good t u.d (z.ledger.F a) := by
    rw [same a la]; exact h.delivered a pa la
  constructor
  · exact eff.1
  · rcases z with ⟨tag,db,ans,keys,nested⟩
    cases tag
    all_goals try exact old
    intro a pa la
    change a ≤ s.count.x.delivered+1 at la
    by_cases e : a = s.count.x.delivered+1
    · subst a; exact eff.2 (.inl rfl)
    exact old a pa (by omega)
  · intro win
    have out : z.tag = .outWin := eq_of_beq win
    have eq : (update s i z).count.x.delivered = s.count.x.delivered := by
      simp only [update,advance,event,out,transition]
    rw [eq]; exact eff.2 (.inr out)

def Typed (x : Path u) :=
  ∀ xs ys (i : Input u), selected x = xs ++ i::ys →
    (process x.tape xs).count.x.out = 0 → RepresentsInput x.tape i

theorem replayEqns (x : Path u) (ok : accepted x) (sec : Secrets x.tape)
    (g : GroupLaws x.tape u) (typed : Typed x) : Equations x.tape u.d (replay x) := by
  suffices all : ∀ xs ys, selected x = xs ++ ys →
      (process x.tape xs).count.x.starts ≤ u.s → Equations x.tape u.d (process x.tape xs) by
    exact all _ [] (List.append_nil _).symm ok.2.1
  intro xs ys part bound
  obtain ⟨zs,rfl⟩ : ∃ zs, xs = zs.reverse := ⟨xs.reverse,by simp⟩
  induction zs generalizing ys with
  | nil =>
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    all_goals simp [process,zero,System]
    intro i hi e; omega
  | cons i zs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at part
    have sn : process x.tape (zs.reverse ++ [i]) =
        stepRequest x.tape (process x.tape zs.reverse) i := by simp [process,List.foldl_append]
    rw [List.reverse_cons,sn] at bound ⊢
    let s := process x.tape zs.reverse
    by_cases live : s.count.x.out = 0
    · have inc : s.count.x.starts ≤ (stepRequest x.tape s i).count.x.starts := by
        simp only [stepRequest,if_pos live,update,advance,event]
        cases (answer x.tape s i).tag <;> simp [transition]
      have lim := Nat.le_trans inc bound
      have prev := ih (i::ys) part lim
      have track := (annotation x.tape zs.reverse).2
      rw [stepRequest,if_pos live]
      apply preserve _ _ _ prev (writesF _ _ _).1
      apply effect sec g _ prev.ledger _ (typed _ _ _ part live)
      intro k m
      have h := track.live k m
      exact ⟨h.1,Nat.le_trans h.2 lim⟩
    · rw [stepRequest,if_neg live] at bound ⊢
      exact ih (i::ys) part bound

theorem original (x : Path u) (ok : accepted x) (sec : Secrets x.tape)
    (g : GroupLaws x.tape u) (typed : Typed x) (win : (replay x).win = true) :
    System x.tape u.d ((replay x).count.x.delivered+1) (replay x).db.F := by
  have h := replayEqns x ok sec g typed
  intro a pa la
  by_cases e : a = (replay x).count.x.delivered+1
  · subst a; exact h.final win
  exact h.delivered a pa (by omega)

#print axioms original
end Audit.Finite.Rows
