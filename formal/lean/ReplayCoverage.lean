import ReadTiming
import EarlyRecords
import RosterGuard
import OriginalRows
import WinningRead
import AffineFold
import FinalCheck

namespace Audit.Finite.Rows.Sessions
open Audit.Concrete
variable {u : Budget}
set_option exponentiation.threshold 600
set_option maxHeartbeats 2000000

-- Focus the remaining protocol facts on the actual output and the
-- request that supplied its challenge. No time ordering of a roster
-- or a binding relative to this request is assumed elsewhere.
def AtRead (x : Path u) (ok : accepted x) (one : 1 < x.tape.n) :=
  (∀ c (pc : 0 < c) (lc : c ≤ u.d), 1 < c →
    terminalCoeff x ok one c pc lc = 0) →
  ∀ (xs ys : List (Input u)) (i : Input u) (r : Roster),
    let cut := Challenge.before x xs i
    let p := cut.1
    selected x = xs ++ i::ys → (process x.tape xs).count.x.out = 0 → cut.2 = true →
    Output x p.key r → FinalRow u x.tape (replay x) p.key p.nonce r →
    ∃ l, Challenge.known p p.key.2.1 = some l ∧ l.l = r ∧
      RosterProof.Timely x p l

theorem atReadOfTiming (x : Path u) (ok : accepted x) (sec : Secrets x.tape)
    (g : GroupLaws x.tape u) (keys : RosterProof.FirstKey x)
    (raw : ∀ key, x.tape.challenge key < 2^256) (short : Short x)
    (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (roster : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j)
    (binding : ¬ ∃ j, matchesAt x.tape.n (Binding.log x) j)
    (ch : ¬ ∃ j, matchesAt (2^256) (Challenge.log x) j)
    (times : Timing x ok g.field.one) : AtRead x ok g.field.one := by
  intro zero xs ys i r cut p part live fresh out row
  have nr := RosterProof.noReuse x sec g keys digest roster
  obtain ⟨l,known,same⟩ := RosterProof.knownAt x nr xs ys i part live fresh r out
  have order := times zero xs ys i r part live fresh out row l known same
  refine ⟨l,known,same,?_⟩
  subst r
  have agree : Agrees x p l := by
    intro j pj lj
    unfold terminal mat count
    rw [row.2.2 j pj lj,Nat.mod_mod,Nat.mod_eq_of_lt (raw p.key)]
    rw [Nat.mul_comm (x.tape.challenge p.key)]
  exact chronological x ok ⟨g.field.one,g.field.inv⟩ nr short raw digest roster binding ch
    xs ys i part live fresh p rfl l known agree l.l out zero order

#print axioms atReadOfTiming

structure ReplayFacts (x : Path u) (ok : accepted x) : Prop where
  group : GroupLaws x.tape u
  typed : Typed x
  firstKey : RosterProof.FirstKey x
  timing : Timing x ok group.field.one

theorem coverage (x : Path u) (ok : accepted x) (ar : Arithmetic x.tape)
    (raw : ∀ key, x.tape.challenge key < 2^256)
    (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (roster : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j)
    (clean : ¬ ∃ j, matchesAt x.tape.n (Binding.log x) j)
    (win : (replay x).win = true) (facts : AtRead x ok ar.one) :
    Coverage x ok ar.one := by
  intro zero
  obtain ⟨q,v,r,out,row⟩ := winner x win
  obtain ⟨xs,ys,i,part,live,fresh,key,vec⟩ := origin x q v row.1
  subst q v
  obtain ⟨l,known,same,timely⟩ := facts zero xs ys i r part live fresh out row
  obtain ⟨each,snapshot⟩ := RosterProof.materialize x ar clean xs ys i part live _ rfl l known timely
  have guard := RosterProof.guard x ar digest roster l snapshot
  subst r
  let p := (Challenge.before x xs i).1
  have agree : Agrees x p l := by
    intro j pj lj
    unfold terminal mat count
    rw [row.2.2 j pj lj,Nat.mod_mod,Nat.mod_eq_of_lt (raw p.key)]
    rw [Nat.mul_comm (x.tape.challenge p.key)]
  have nd := priorAt x (Nat.lt_trans Nat.zero_lt_one ar.one) clean xs ys i part
  obtain ⟨a,b,coef,slope,eq⟩ := affine x ok p l ar (cutOps x xs i).1 nd each agree guard
  exact ⟨xs,ys,i,l,a,b,part,live,fresh,known,coef,slope,eq⟩

theorem extractReplay {A W C : Type} {g : Games A W} {a : A}
    (m : Selection.Model g a C) (w : W) (hw : w ∈ g.xs) (sec : Secrets (g.run a w).tape)
    (digestClean : ¬ ∃ j, matchesAt (2^512) (digestLog (g.run a w)) j)
    (rosterClean : ¬ ∃ j, matchesAt g.n (RosterLog.log (g.run a w)) j)
    (bindingClean : ¬ ∃ j, matchesAt g.n (Binding.log (g.run a w)) j)
    (challengeClean : ¬ ∃ j, matchesAt (2^256) (Challenge.log (g.run a w)) j)
    (win : (replay (g.run a w)).win = true)
    (h : ReplayFacts (g.run a w) (g.within a w)) : Extracts (g.run a w) := by
  rw [← g.order a w] at bindingClean rosterClean
  apply checkedCertificate _ (ok := g.within a w) (shortGame g a w) challengeClean
  exact ⟨h.group.field,original _ (g.within a w) sec h.group h.typed win,
    coverage _ _ ⟨h.group.field.one,h.group.field.inv⟩ (rawBound m w hw)
    digestClean rosterClean bindingClean win
      (atReadOfTiming _ (g.within a w) sec h.group h.firstKey (rawBound m w hw)
        (shortGame g a w) digestClean rosterClean bindingClean challengeClean h.timing)⟩

#print axioms coverage
#print axioms extractReplay
end Audit.Finite.Rows.Sessions
