import EquationRows
namespace Audit.Finite.Rows
open Audit.Concrete
set_option maxHeartbeats 2500000
variable {u : Budget} {t : Tape}

structure GroupLaws (t : Tape) (u : Budget) : Prop where
  field : Field t u.d
  gen : t.log t.G = 1
  identity : t.log 0 = 0

structure LedgerValid (t : Tape) (d : Nat) (s : Ledger) : Prop where
  lists : ∀ k l, s.lists k = some l → Represents t d l.Q l.v
  bindings : ∀ k b, s.bindings k = some b → b.b < t.n
  first : ∀ k v, s.first k = some v → Represents t d k.1 v

def RepresentsInput (t : Tape) (i : Input u) :=
  let q := i.arg
  (i.port = .finish ∨ i.port = .bind ∨ i.port = .chal ∨ i.port = .output →
    Represents t u.d q.U.x q.U.v) ∧
  (i.port = .finish ∨ i.port = .bind → Represents t u.d q.V.x q.V.v) ∧
  (i.port = .finish ∨ i.port = .list ∨ i.port = .output →
    ∀ p ∈ q.ps, Represents t u.d p.x p.v)

theorem rosterValid (sec : Secrets t) (g : GroupLaws t u)
    (s : Ledger) (h : LedgerValid t u.d s) (ps : List Point)
    (rep : ∀ p ∈ ps, Represents t u.d p.x p.v) :
    let a := roster t s ps
    LedgerValid t u.d a.1 ∧ Represents t u.d a.2.1.Q a.2.1.v := by
  have empty : Represents t u.d 0 (fun _ => 0) := by
    unfold Represents
    rw [g.identity,zeroDot t _ _ (fun _ _ _ => rfl)]; simp
  have honest : Represents t u.d (t.Y 1) (unit 1) := by
    have ld : 1 ≤ u.d := by unfold Budget.d; omega
    unfold Represents
    rw [basisDot t _ 1 u.d (by decide) (fun _ _ _ => rfl),if_pos ld]
    simp [unit,Nat.mod_eq_of_lt (g.field.logs 1 (by decide) ld)]
  unfold roster; dsimp only
  split
  · rename_i l hit; exact ⟨h,h.lists _ l hit⟩
  · let z := (roster t s ps).2.1
    have valid : Represents t u.d z.Q z.v := by
      unfold z roster
      rename_i miss
      simp only [miss]
      split
      · generalize eq : ps.zipIdx = xs
        have all : ∀ a ∈ xs, Represents t u.d a.1.x a.1.v := by
          intro a ma; apply rep
          have m := List.mem_map_of_mem (f := Prod.fst) ma
          simpa [← eq] using m
        clear eq
        suffices aux : ∀ a : Roster, Represents t u.d a.Q a.v →
            let l := xs.foldl (fun (a : Roster) (P,i) =>
              let v := if i = 1 then 1 else t.weight (t.digest (names ps)) P.x%t.n
              let b := P.x == t.Y 1
              let w := if b then unit 1 else P.v
              ⟨t.add a.Q (t.mul v P.x),mix t a.v w v,if b then v else a.alpha⟩) a
            Represents t u.d l.Q l.v by
          exact aux _ empty
        induction xs with
        | nil => exact fun _ ha => ha
        | cons pair xs ih =>
          intro a ha
          apply ih (fun p hp => all p (by simp [hp]))
          apply mixRep sec ha
          split
          · rename_i e; rw [eq_of_beq e]; exact honest
          exact all pair (by simp)
      · exact empty
    unfold z roster at valid
    rename_i miss
    simp only [miss] at valid
    refine ⟨⟨?_,h.bindings,h.first⟩,valid⟩
    intro k l e
    simp only [put] at e; split at e
    · cases e; exact valid
    exact h.lists _ _ e

theorem challengeValid {d : Nat} (s : Ledger) (h : LedgerValid t d s)
    (R : Point) (Q : Nat) (m : Msg) (rep : Represents t d R.x R.v) :
    LedgerValid t d (challenge t s R Q m).1 ∧
    Represents t d R.x (challenge t s R Q m).2.2 ∧
    (challenge t s R Q m).1.bindings = s.bindings := by
  unfold challenge; dsimp only
  split
  · rename_i w hit; exact ⟨h,h.first _ w hit,rfl⟩
  · refine ⟨⟨h.lists,h.bindings,?_⟩,rep,rfl⟩
    intro k v e; simp only [put] at e; split at e
    · rename_i eq; subst k; cases e; exact rep
    exact h.first _ _ e

theorem bindingValid (sec : Secrets t) (g : GroupLaws t u)
    (s : Ledger) (h : LedgerValid t u.d s) (U V : Point) (Q : Nat) (m : Msg)
    (a : Represents t u.d U.x U.v) (b : Represents t u.d V.x V.v) :
    LedgerValid t u.d (binding t s U V Q m).1 ∧ (binding t s U V Q m).2.1.b < t.n := by
  unfold binding; dsimp only
  split
  · rename_i z hit; exact ⟨h,h.bindings _ z hit⟩
  let r := t.binding (U.x,V.x,Q,m)%t.n
  let R : Point := ⟨t.add U.x (t.mul r V.x),mix t U.v V.v r⟩
  obtain ⟨good,_,_⟩ := challengeValid s h R Q m (mixRep sec a b r)
  have lt : r < t.n := Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one g.field.one)
  refine ⟨⟨good.lists,?_,good.first⟩,lt⟩
  intro k z e; simp only [put] at e; split at e
  · cases e; exact lt
  exact good.bindings _ _ e
end Audit.Finite.Rows
