import RosterOwner
import EarlyRecords
namespace Audit.Finite.Rows.RosterProof
open Audit.Concrete RosterLog
variable {u : Budget}
set_option maxHeartbeats 2000000

theorem seenPrior (t : Tape) (xs : List (Input u)) :
    ∀ w ∈ (book t xs).hist.prior, w.key.2.1 ∈ (book t xs).keys := by
  obtain ⟨zs,rfl⟩ : ∃ zs, xs = zs.reverse := ⟨xs.reverse,by simp⟩
  induction zs with
  | nil => simp [book,replayBook]
  | cons i zs ih =>
    rw [List.reverse_cons,snoc]
    split
    · intro w hw
      simp only [observe,Challenge.observe] at hw
      rcases List.mem_append.mp hw with new|old
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp new
        simp only [Challenge.prepare] at hb ⊢
        split at hb
        · rename_i both
          have nested := (Bool.and_eq_true_iff.mp both).1
          simp [observe,nested,Challenge.prepare,(Bool.and_eq_true_iff.mp both).2]
        · simp at hb
      simp [observe,ih w old]
    exact ih

theorem priorOwner (x : Path u) (nr : NoReuse x)
    (xs ys : List (Input u)) (part : selected x = xs ++ ys)
    (w : Challenge.Prior) (hw : w ∈ (Challenge.replayHistory x.tape xs {} {}).prior) :
    owner (Challenge.replayHistory x.tape xs {} {}) w =
      find (book x.tape (selected x)) w.key.2.1 := by
  have h : (book x.tape xs).hist = Challenge.replayHistory x.tape xs {} {} :=
    historyEq _ _ _ _
  have seen := seenPrior x.tape xs w (by rw [h]; exact hw)
  rw [persistsKey x nr xs ys part _ seen]
  unfold find
  rw [h]; rfl

theorem knownFrozen (x : Path u) (nr : NoReuse x) (xs ys : List (Input u))
    (i : Input u) (part : selected x = xs ++ i::ys)
    (live : (process x.tape xs).count.x.out = 0)
    (w : Challenge.Prior) (mem : w ∈ (Challenge.before x xs i).1.prior) :
    find (book x.tape (selected x)) w.key.2.1 =
      Challenge.known (Challenge.before x xs i).1 w.key.2.1 := by
  have h : (book x.tape xs).hist = Challenge.replayHistory x.tape xs {} {} := historyEq _ _ _ _
  have prior : (Challenge.before x xs i).1.prior = (book x.tape xs).hist.prior := by
    rw [h]; simp only [Challenge.before,Challenge.schedule,Challenge.prepare]; split <;> rfl
  rw [prior] at mem
  have seen := seenPrior x.tape xs w mem
  have same := (frozen x.tape (process x.tape xs) i _ (nr xs _ i part live) _ seen).2
  rw [persistsKey x nr xs _ part _ seen,← same]
  unfold find
  simp only [observe,h,Challenge.observe]
  rfl

-- Only membership at registration remains. Owner equality follows
-- from the two prefix lookups having the same final value.
def BeforeList (x : Path u) (l : Challenge.Registered) (w : Challenge.Prior) :=
  ∀ (xs ys : List (Input u)) (i : Input u), selected x = xs ++ i::ys →
    (process x.tape xs).count.x.out = 0 → RecordAt x.tape (process x.tape xs) i l →
    w ∈ (Challenge.replayHistory x.tape xs {} {}).prior

theorem earlyOfMem (x : Path u) (nr : NoReuse x) (xs ys : List (Input u))
    (i : Input u) (part : selected x = xs ++ i::ys)
    (live : (process x.tape xs).count.x.out = 0)
    (l : Challenge.Registered) (w : Challenge.Prior)
    (mem : w ∈ (Challenge.before x xs i).1.prior) (o : Challenge.Registered)
    (own : Challenge.known (Challenge.before x xs i).1 w.key.2.1 = some o)
    (early : BeforeList x l w) : Early x l w o := by
  intro pre post a splitAt running reg
  have hw := early _ _ _ splitAt running reg
  exact ⟨hw,(priorOwner x nr pre _ splitAt w hw).trans
    ((knownFrozen x nr xs ys i part live w mem).trans own)⟩

#print axioms earlyOfMem
end Audit.Finite.Rows.RosterProof
