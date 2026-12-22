import TraceReduction
set_option exponentiation.threshold 600
set_option maxHeartbeats 2000000
namespace Audit.Finite.Rows.Sessions
open Audit.Concrete RosterProof RosterLog
variable {u : Budget}

-- The conditions on a live request that the interpreter does not check.
-- Point arguments carry correct representations with reduced
-- coefficients. A fresh eligible roster has distinct key names and a
-- first key that is not the identity.
structure AdmissibleAt (t : Tape) (s : DriverState) (i : Input u) : Prop where
  typed : RepresentsInput t i
  nonce : Coeff t u.d i.arg.U.v
  points : ∀ p ∈ i.arg.ps, Coeff t u.d p.v
  keys : fresh t s i (answer t s i) →
    (names i.arg.ps).Nodup ∧ ∃ p ps, i.arg.ps = p::ps ∧ t.log p.x%t.n ≠ 0

def Admissible (x : Path u) :=
  ∀ (xs ys : List (Input u)) (i : Input u), selected x = xs ++ i::ys →
    (process x.tape xs).count.x.out = 0 → AdmissibleAt x.tape (process x.tape xs) i

theorem typedOf (x : Path u) (adm : Admissible x) : Typed x :=
  fun xs ys i part live => (adm xs ys i part live).typed

theorem firstKeyOf (x : Path u) (adm : Admissible x) : FirstKey x :=
  fun xs ys i part live init => ((adm xs ys i part live).keys init).2

theorem timingOf (x : Path u) (ok : accepted x) (one : 1 < x.tape.n)
    (adm : Admissible x) : Timing x ok one := by
  intro _ xs ys i r cut p part live _ _ _ l known _ j lj a _
  have pos := Nat.lt_trans Nat.zero_lt_one one
  have m : p.n = x.tape.n := (cutOps x xs i).1
  have ha : 0 < a ∧ a+1 ≤ u.d := by unfold Budget.d; omega
  rw [m]
  split
  · have mem : l ∈ (Challenge.before x xs i).1.lists := List.mem_of_find?_eq_some known
    obtain ⟨pre,post,k,part',running,_,_,pts⟩ := registration x xs ys i part live l mem
    have red := (adm pre post k part' running).points
    intro v hv
    rw [pts,points] at hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    have both (c : Nat) (pc : 0 < c) (lc : c ≤ u.d) :
        (if q.x == x.tape.Y 1 then unit 1 else q.v) c < x.tape.n := by
      split
      · unfold unit; split <;> omega
      · exact red q hq c pc lc
    exact ⟨both a ha.1 (by omega),both (a+1) (by omega) ha.2⟩
  · have red := (adm xs ys i part live).nonce
    have both (c : Nat) (pc : 0 < c) (lc : c ≤ u.d) : p.nonce c < x.tape.n := by
      simp only [p,cut,Challenge.before,Challenge.schedule,Challenge.prepare]
      split
      · exact Nat.mod_lt _ pos
      · exact red c pc lc
    exact ⟨both a ha.1 (by omega),both (a+1) (by omega) ha.2⟩

theorem factsOf (x : Path u) (ok : accepted x) (g : GroupLaws x.tape u)
    (adm : Admissible x) : ReplayFacts x ok :=
  ⟨g,typedOf x adm,firstKeyOf x adm,timingOf x ok g.field.one adm⟩

#print axioms factsOf
end Audit.Finite.Rows.Sessions

namespace Audit.Finite.Source
open Audit.Concrete
variable {A W : Type} (s : Source A W) (l : s.Law)

-- The product evidence of an admissible adversary. Besides the product
-- model it takes distinct key names on every product tape, and the group
-- laws and admissibility on the sampled worlds. No fact about a clean
-- winning trace is supplied.
def admissibleEvidence (a : A) {C : Type} (model : Selection.Model (s.game l) a C)
    (distinct : model.Distinct)
    (laws : ∀ w ∈ (s.game l).xs, Rows.GroupLaws (s.tape w.2) s.u)
    (adm : ∀ w ∈ (s.game l).xs, Rows.Sessions.Admissible ((s.game l).run a w)) :
    s.ProductEvidence l a C where
  model := model
  distinct := distinct
  scanInputs := fun w hw _ _ _ _ _ _ => Rows.Sessions.factsOf _ _ (laws w hw) (adm w hw)

theorem admissibleReduction (a : A) {C : Type} (model : Selection.Model (s.game l) a C)
    (distinct : model.Distinct)
    (laws : ∀ w ∈ (s.game l).xs, Rows.GroupLaws (s.tape w.2) s.u)
    (adm : ∀ w ∈ (s.game l).xs, Rows.Sessions.Admissible ((s.game l).run a w)) :
    let g := s.game l
    g.family.shift (g.family.probability (g.family.realWin a)) ≤
      g.family.probability (fun w => recovered (g.run a w)) :=
  s.productReduction l a (s.admissibleEvidence l a model distinct laws adm)

#print axioms admissibleReduction
end Audit.Finite.Source
