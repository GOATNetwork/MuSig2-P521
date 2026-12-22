import SlopeCut
namespace Audit.Finite.Rows.Sessions
open Audit.Concrete RosterProof RosterLog
variable {u : Budget}
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

theorem registerKeep (t : Tape) (st : DriverState) (i : Input u) (tag : Tag)
    (g : Binding.Book) (r : Roster) (m : r ∈ g.lists) :
    r ∈ (Binding.register t st i tag g).lists := by
  unfold Binding.register
  split
  · exact List.mem_cons_of_mem _ m
  · exact m

theorem registerHead (t : Tape) (st : DriverState) (i : Input u) (g : Binding.Book)
    (init : fresh t st i (answer t st i)) :
    (roster t st.db i.arg.ps).2.1 ∈ (Binding.register t st i (answer t st i).tag g).lists := by
  have add := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp init).1).1
  have elig := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp init).1).2
  have miss := (Bool.and_eq_true_iff.mp init).2
  unfold Binding.register
  rw [if_pos ⟨add,elig,miss⟩]
  exact List.mem_cons_self

theorem listsPersist (t : Tape) (xs : List (Input u)) (st : DriverState)
    (g : Binding.Book) (r : Roster) (m : r ∈ g.lists) :
    r ∈ (Binding.replayBook t xs st g).lists := by
  induction xs generalizing st g with
  | nil => exact m
  | cons i is ih =>
    simp only [Binding.replayBook]
    apply ih
    split
    · rw [observeLists]; exact registerKeep _ _ _ _ _ _ m
    · exact m

-- A binding drawn at or after the registration of a roster with zero
-- aggregate slope difference equals the quotient of two coordinates of
-- the roster vector, which the binding log lists for every earlier list.
theorem beforeList (x : Path u) (ar : Arithmetic x.tape)
    (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (clean : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j)
    (bind : ¬ ∃ j, matchesAt x.tape.n (Binding.log x) j)
    (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (l : Challenge.Registered) (mem : l ∈ (Challenge.before x xs i).1.lists)
    (j : Nat) (lj : j < u.s) (inside : Challenge.inK l (2*j+2))
    (nzp : ∃ v ∈ l.points, v (2*j+2)%x.tape.n ≠ 0)
    (w : Challenge.Prior) (r : Roster) (del : Delivery x j w r)
    (agg : Challenge.sub x.tape.n (l.l.v (2*j+3)) (w.b*l.l.v (2*j+2))%x.tape.n = 0) :
    BeforeList x l w := by
  intro pre post k splitAt running reg
  have pos := Nat.lt_trans Nat.zero_lt_one ar.one
  have act := rosterActive x ar digest clean xs ys i part live l mem j lj inside nzp
  obtain ⟨pre',post',c,part',live',nested,rfl⟩ := deliveryOrigin x j w r del
  have hit : Binding.ratio x.tape (l.l.v (2*j+3)) (l.l.v (2*j+2)) =
      some (drawn x.tape (process x.tape pre') c).b :=
    ratioHit ar _ _ _ (Nat.mod_lt _ pos) act (subZero _ _ _ pos agg).symm
  have head (g : Binding.Book) :
      l.l ∈ (Binding.register x.tape (process x.tape pre) k
        (answer x.tape (process x.tape pre) k).tag g).lists := by
    rw [reg.2.1]; exact registerHead _ _ _ _ reg.1
  have same (e : pre' = pre) (f : c = k) : False := by
    subst e f
    apply bind
    apply Binding.detected x _ post' c part' live' nested
    exact Binding.Target.roster l.l j (head _) lj hit
  rcases List.append_eq_append_iff.mp (splitAt.symm.trans part') with ⟨a',e1,e2⟩|⟨c',e1,e2⟩
  · cases a' with
    | nil =>
      rw [List.append_nil] at e1
      rw [List.nil_append] at e2
      injection e2 with f _
      exact False.elim (same e1 f.symm)
    | cons a mid =>
      rw [List.cons_append] at e2
      injection e2 with f _
      subst f e1
      apply False.elim
      apply bind
      apply Binding.detected x _ post' c part' live' nested
      refine Binding.Target.roster l.l j (registerKeep _ _ _ _ _ _ ?_) lj hit
      rw [Binding.cut]
      simp only [Binding.replayBook]
      refine listsPersist _ _ _ _ _ ?_
      change _ ∈ (if (process x.tape pre).count.x.out = 0 then _ else _ : Binding.Book).lists
      rw [if_pos running,observeLists]
      exact head _
  · cases c' with
    | nil =>
      rw [List.append_nil] at e1
      rw [List.nil_append] at e2
      injection e2 with f _
      exact False.elim (same e1.symm f)
    | cons a mid =>
      rw [List.cons_append] at e2
      injection e2 with f _
      subst f
      have m := priorKeep x.tape (pre'++[c]) mid _ (drawnPrior x.tape pre' c live' nested)
      rw [List.append_assoc,List.singleton_append] at m
      rwa [e1]

#print axioms beforeList
end Audit.Finite.Rows.Sessions
