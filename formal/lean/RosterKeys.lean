import AffineFold
import RosterGuard
import LedgerEquations

namespace Audit.Finite.Rows.RosterProof
open Audit.Concrete RosterLog
variable {u : Budget}
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

-- The first column has random weight. Only its public key needs to be
-- nonidentity for the point comparison, even when the honest key is second.
def FirstKey (x : Path u) :=
  ∀ (xs ys : List (Input u)) (i : Input u),
    let s := process x.tape xs
    selected x = xs ++ i::ys → s.count.x.out = 0 →
    fresh x.tape s i (answer x.tape s i) →
    ∃ p ps, i.arg.ps = p::ps ∧ x.tape.log p.x % x.tape.n ≠ 0

theorem rosterLog (t : Tape) (sec : Secrets t) (zero : t.log 0 = 0)
    (s : Ledger) (ps : List Point) (miss : (s.lists (names ps)).isNone)
    (elig : eligible t ps) :
    t.log (roster t s ps).2.1.Q = sum t.n Column.log (columns t ps) := by
  simp only [Option.isNone_iff_eq_none] at miss
  simp only [roster,miss,elig,if_true,columns,sum,List.foldl_map]
  generalize ps.zipIdx = xs
  suffices aux : ∀ a : Roster,
      t.log (xs.foldl (fun (a : Roster) (P,i) =>
        let b := if i = 1 then 1 else t.weight (t.digest (names ps)) P.x%t.n
        let w := if P.x == t.Y 1 then unit 1 else P.v
        ⟨t.add a.Q (t.mul b P.x),mix t a.v w b,if P.x == t.Y 1 then b else a.alpha⟩) a).Q =
      xs.foldl (fun v (P,i) => (v +
        (if i = 1 then 1 else t.weight (t.digest (names ps)) P.x)*t.log P.x)%t.n) (t.log a.Q) by
    have h := aux ⟨0,fun _ => 0,0⟩
    simp only [zero] at h
    exact h
  induction xs with
  | nil => exact fun _ => rfl
  | cons pair xs ih =>
    obtain ⟨P,i⟩ := pair
    intro a
    rw [List.foldl_cons,List.foldl_cons,ih]
    congr 1
    simp only [sec.add,sec.mul]
    split
    · rw [Nat.add_mod_mod]
    rw [Nat.mod_mul_mod,Nat.add_mod_mod]

theorem solveTarget {t : Tape} (ar : Arithmetic t) (a b c y : Nat)
    (nz : b%t.n ≠ 0) (eq : (a+b*c)%t.n = y) :
    c%t.n = Challenge.sub t.n y a * t.inv (b%t.n)%t.n := by
  have pos := Nat.lt_trans Nat.zero_lt_one ar.one
  have back := Sessions.subRestore t.n y a pos
  rw [← eq,Nat.mod_mod,Nat.add_comm a] at back
  have h := cancel _ _ _ _ pos back
  rw [← eq,Nat.add_comm a]
  have inv := ar.inv _ (Nat.mod_lt _ pos) nz
  rw [← Nat.mod_mul_mod,h,Nat.mod_mul_mod,Nat.mul_comm b c,
      Nat.mul_assoc,← Nat.mul_mod_mod c,← Nat.mod_mul_mod b,inv,Nat.mul_one]

theorem pointHit (t : Tape) (ar : Arithmetic t) (cs : List Column)
    (nd : (cs.map Column.index).Nodup)
    (pivot : ∃ a ∈ cs, a.index ≠ 1 ∧ a.log%t.n ≠ 0) (Q : Nat)
    (eq : t.log Q = sum t.n Column.log cs) :
    ∃ z, affine t cs Column.log (t.log Q) = some z ∧ z.raw%t.n = z.target := by
  let pred := fun a : Column => a.index != 1 && a.log%t.n != 0
  cases hit : cs.find? pred with
  | none =>
    obtain ⟨a,mem,ne,nz⟩ := pivot
    have no := List.find?_eq_none.mp hit a mem
    simp [pred,ne,nz] at no
  | some a =>
    have nz := List.find?_some hit
    simp [pred] at nz
    let r := rest t.n Column.log a.index cs
    refine ⟨⟨a.raw,Challenge.sub t.n (t.log Q) r * t.inv (a.log%t.n)%t.n,
      .weight a.addr.1 a.addr.2⟩,?_,?_⟩
    · unfold affine; rw [hit]; rfl
    · exact solveTarget ar r a.log a.raw (t.log Q) nz.2
        ((remove _ _ a cs nd (List.mem_of_find?_eq_some hit)).trans eq.symm)

abbrev book (t : Tape) (xs : List (Input u)) := replayBook t xs {} {}

def NoReuse (x : Path u) :=
  ∀ (xs ys : List (Input u)) (i : Input u),
    let s := process x.tape xs
    selected x = xs ++ i::ys → s.count.x.out = 0 →
    fresh x.tape s i (answer x.tape s i) →
    (roster x.tape s.db i.arg.ps).2.1.Q ∉ (book x.tape xs).keys

theorem noReuse (x : Path u) (sec : Secrets x.tape) (g : GroupLaws x.tape u)
    (keys : FirstKey x) (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (clean : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j) : NoReuse x := by
  intro xs ys i s part live init old
  have first := keys xs ys i part live init
  have pivot : ∃ a ∈ columns x.tape i.arg.ps, a.index ≠ 1 ∧ a.log%x.tape.n ≠ 0 := by
    obtain ⟨p,ps,e,h⟩ := first
    rw [e]
    unfold columns
    exact ⟨_,List.mem_map.mpr ⟨(p,0),by simp [List.zipIdx_cons],rfl⟩,by exact Nat.zero_ne_one,h⟩
  have elig := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp init).1).2
  have miss := (Bool.and_eq_true_iff.mp init).2
  have eq := rosterLog x.tape sec g.identity s.db i.arg.ps miss elig
  obtain ⟨z,target,hit⟩ := pointHit x.tape ⟨g.field.one,g.field.inv⟩ _
    (indexND _ _) pivot _ eq
  have free : unseen x.tape i.arg.ps (book x.tape xs) :=
    Classical.byContradiction (fun bad => digest (screened x xs ys i part live init bad))
  exact clean (detected x xs ys i part live init free z
    (.point _ (List.mem_cons_of_mem _ old) target) hit)
#print axioms noReuse
end Audit.Finite.Rows.RosterProof
