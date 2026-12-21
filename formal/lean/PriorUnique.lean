import ChallengeLog
import ScanRelation
namespace Audit.Finite.Rows
open Audit.Concrete
variable {u : Budget}
set_option maxHeartbeats 2000000

def Aligned (n : Nat) (g : Binding.Book) (h : Challenge.History) :=
  h.prior.map Challenge.Prior.b = g.residues ∧ g.residues.Nodup ∧
  ∀ b ∈ g.residues, b < n

theorem alignedStep (t : Tape) (st : DriverState) (i : Input u) (z : Result)
    (g : Binding.Book) (h : Challenge.History)
    (pos : 0 < t.n) (old : Aligned t.n g h)
    (fresh : z.nested = true →
      t.binding (i.arg.U.x,i.arg.V.x,Binding.aggregate t st i z.tag,i.arg.m)%t.n ∉ g.residues) :
    Aligned t.n (Binding.observe t st i z g) (Challenge.observe t st i z h) := by
  have reg : (Binding.register t st i z.tag g).residues = g.residues := by
    unfold Binding.register; split <;> rfl
  unfold Binding.observe Challenge.observe Challenge.prepare
  dsimp only
  split
  · rename_i e
    have ne := fresh (Bool.and_eq_true_iff.mp e).1
    simp only [Binding.nested,Binding.remember]
    split <;> simp only [Aligned,Binding.install,reg,Option.toList_some,List.cons_append,
      List.nil_append,List.map_nil,List.map_cons,old.1,List.nodup_cons,ne,old.2.1,true_and]
    all_goals
      refine ⟨by simp,?_⟩
      intro b m
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.mod_lt _ pos
      exact old.2.2 _ m
  · split
    · simp only [Binding.remember]
      split <;> simpa only [Aligned,reg,Option.toList_none,List.nil_append] using old
    · simpa only [Aligned,reg,Option.toList_none,List.nil_append] using old

theorem alignedPrefix (x : Path u) (pos : 0 < x.tape.n)
    (clean : ¬ ∃ j, matchesAt x.tape.n (Binding.log x) j)
    (xs ys : List (Input u)) (part : selected x = xs ++ ys) :
    Aligned x.tape.n (Binding.replayBook x.tape xs {} {})
      (Challenge.replayHistory x.tape xs {} {}) := by
  obtain ⟨zs,rfl⟩ : ∃ zs, xs = zs.reverse := ⟨xs.reverse,by simp⟩
  induction zs generalizing ys with
  | nil => exact ⟨rfl,List.nodup_nil,by simp [Binding.replayBook]⟩
  | cons i zs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at part
    have prev := ih (i::ys) part
    rw [List.reverse_cons,Binding.cut,Challenge.cut]
    simp only [Binding.replayBook,Challenge.replayHistory]
    split
    · rename_i live
      apply alignedStep _ _ _ _ _ _ pos prev
      intro fresh mem
      apply clean
      apply Binding.detected x zs.reverse ys i part live fresh
      apply Binding.Target.prior
      unfold Binding.register
      split <;> exact mem
    exact prev

def DistinctPrior (p : Challenge.Cut) :=
  (p.prior.map Challenge.Prior.b).Nodup ∧ ∀ w ∈ p.prior, w.b < p.n

theorem priorAt (x : Path u) (pos : 0 < x.tape.n)
    (clean : ¬ ∃ j, matchesAt x.tape.n (Binding.log x) j)
    (xs ys : List (Input u)) (i : Input u) (part : selected x = xs ++ i::ys) :
    DistinctPrior (Challenge.before x xs i).1 := by
  have h := alignedPrefix x pos clean xs (i::ys) part
  have r : ∀ w ∈ (Challenge.replayHistory x.tape xs {} {}).prior, w.b < x.tape.n := by
    intro w hw
    apply h.2.2
    rw [← h.1]; exact List.mem_map.mpr ⟨w,hw,rfl⟩
  simp only [Challenge.before,Challenge.schedule,Challenge.prepare]
  split <;> exact ⟨h.1.symm ▸ h.2.1,r⟩

theorem cancelFactor {t : Tape} (ar : Arithmetic t) (a b x : Nat)
    (ha : a < t.n) (hb : b < t.n) (ne : x%t.n ≠ 0)
    (eq : a*x%t.n = b*x%t.n) : a = b := by
  have inv := ar.inv _ (Nat.mod_lt x (Nat.lt_trans Nat.zero_lt_one ar.one)) ne
  have red (v) (hv : v < t.n) : v*x*t.inv (x%t.n)%t.n = v := by
    rw [Nat.mul_assoc,← Nat.mul_mod_mod v,← Nat.mod_mul_mod x,inv,
      Nat.mul_one,Nat.mod_eq_of_lt hv]
  have h := mulCong _ _ _ (t.inv (x%t.n)) eq
  rwa [red a ha,red b hb] at h

theorem uniqueFilter (xs : List Challenge.Prior) (q : Challenge.Prior → Bool)
    (nd : (xs.map Challenge.Prior.b).Nodup) (w : Challenge.Prior)
    (mem : w ∈ xs) (yes : q w)
    (only : ∀ z ∈ xs, q z → z.b = w.b) : xs.filter q = [w] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with e|m
    · subst a
      rw [List.filter_cons,if_pos yes]
      have none : xs.filter q = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz h
        exact absent (List.mem_map.mpr ⟨z,hz,only z (by simp [hz]) h⟩)
      rw [none]
    · have no : ¬ q a := fun h => absent (List.mem_map.mpr
        ⟨w,m,(only a (by simp) h).symm⟩)
      rw [List.filter_cons,if_neg no]
      exact ih tail m (fun z hz => only z (by simp [hz]))

def Anchor (p : Challenge.Cut) (l : Challenge.Registered) (i : Nat) :=
  if Challenge.inK l i then ∃ v ∈ l.points, v i % p.n ≠ 0
  else p.nonce i % p.n ≠ 0

theorem singlePrior {t : Tape} (ar : Arithmetic t) (p : Challenge.Cut)
    (modulus : p.n = t.n) (nd : DistinctPrior p)
    (l : Challenge.Registered) (i : Nat) (anchor : Anchor p l i)
    (w : Challenge.Prior) (mem : w ∈ p.prior) (yes : Challenge.qualify p l i w) :
    p.prior.filter (Challenge.qualify p l i) = [w] := by
  apply uniqueFilter _ _ nd.1 w mem yes
  intro z hz ok
  have hz' := (Bool.and_eq_true_iff.mp ok).2
  have hw' := (Bool.and_eq_true_iff.mp yes).2
  have small (a) (ma : a ∈ p.prior) : a.b < t.n := modulus ▸ nd.2 a ma
  unfold Anchor at anchor
  split at anchor
  · rename_i inside
    obtain ⟨v,hv,ne⟩ := anchor
    rw [if_pos inside] at hz' hw'
    have eq := (eq_of_beq (List.all_eq_true.mp hz' v hv)).symm.trans
      (eq_of_beq (List.all_eq_true.mp hw' v hv))
    rw [modulus] at ne eq
    exact cancelFactor ar _ _ _ (small z hz) (small w mem) ne eq
  · rename_i outside
    rw [if_neg outside] at hz' hw'
    have eq := (eq_of_beq hz').symm.trans (eq_of_beq hw')
    rw [modulus] at anchor eq
    exact cancelFactor ar _ _ _ (small z hz) (small w mem) anchor eq

#print axioms priorAt
#print axioms singlePrior
end Audit.Finite.Rows
