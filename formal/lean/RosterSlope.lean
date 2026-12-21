import RosterAffine
import AffineFold
import EquationRows
namespace Audit.Finite.Rows.RosterProof
open Audit.Concrete RosterLog Sessions
set_option maxHeartbeats 3000000

def slope (n : Nat) (hs : List Nat) (v : Vec) :=
  hs.zipIdx.foldl (fun acc (b,j) => Challenge.sub n acc (b*v (2*j+2))) (v 1)

def charge (hs : List Nat) (v : Vec) (j : Nat) := hs[j]?.getD 0 * v (2*j+2)

theorem slopeAdd (n : Nat) (hs : List Nat) (b : Nat) (v : Vec) :
    slope n (hs++[b]) v = Challenge.sub n (slope n hs v) (b*v (2*hs.length+2)) := by
  simp [slope,List.zipIdx_append]

theorem subMix (n a b v w m : Nat) (pos : 0 < n) :
    Challenge.sub n ((a+b*m)%n) ((v+w*m)%n) =
      (Challenge.sub n a v + Challenge.sub n b w*m)%n := by
  have h := evaluate m (subRestore n a v pos) (subRestore n b w pos)
  have g := subRestore n ((a+b*m)%n) ((v+w*m)%n) pos
  rw [Nat.add_mod_mod,Nat.mod_mod] at g
  have eq := cancel _ _ _ _ pos (g.trans h.symm)
  unfold Challenge.sub at *
  rwa [Nat.mod_mod] at eq

theorem subMod (n a b : Nat) : Challenge.sub n (a%n) b = Challenge.sub n a b := by
  by_cases z : n = 0
  · simp [Challenge.sub,z]
  have p : 0 < n := by omega
  have h := subRestore n (a%n) b p
  rw [Nat.mod_mod] at h
  have eq := cancel _ _ _ _ p (h.trans (subRestore n a b p).symm)
  unfold Challenge.sub at *
  simpa using eq

theorem mixSlope (t : Tape) (pos : 0 < t.n) (hs : List Nat) (a b : Vec) (m : Nat) :
    slope t.n hs (mix t a b m)%t.n =
      (slope t.n hs a + slope t.n hs b*m)%t.n := by
  obtain ⟨xs,rfl⟩ : ∃ xs, hs = xs.reverse := ⟨hs.reverse,by simp⟩
  induction xs with
  | nil => simp [slope,mix,Nat.mul_comm m]
  | cons c xs ih =>
    rw [List.reverse_cons,slopeAdd,slopeAdd,slopeAdd]
    let j := 2*xs.reverse.length+2
    have e : (c*mix t a b m j)%t.n = (c*a j+c*b j*m)%t.n := by
      simp only [mix,Nat.mul_mod_mod,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm m (b j)]
    rw [← subMod t.n (slope t.n xs.reverse (mix t a b m)),ih]
    have eq := subMix t.n (slope t.n xs.reverse a) (slope t.n xs.reverse b)
      (c*a j) (c*b j) m pos
    unfold Challenge.sub at *
    simp only [Nat.mod_mod,e,j] at *
    exact eq

theorem basisSlope (n : Nat) (hs : List Nat) (v : Vec)
    (zero : ∀ j, v (2*j+2) = 0) : slope n hs v%n = v 1%n := by
  obtain ⟨xs,rfl⟩ : ∃ xs, hs = xs.reverse := ⟨hs.reverse,by simp⟩
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons,slopeAdd,zero]
    simp [Challenge.sub,ih]

theorem weighted (t : Tape) (pos : 0 < t.n) (hs : List Nat) (cs : List Column) :
    slope t.n hs (cs.foldl (fun v a => mix t v a.vec a.raw) (fun _ => 0))%t.n =
      RosterProof.sum t.n (fun a => slope t.n hs a.vec) cs := by
  obtain ⟨xs,rfl⟩ : ∃ xs, cs = xs.reverse := ⟨cs.reverse,by simp⟩
  induction xs with
  | nil => exact (basisSlope _ _ (fun _ => 0) (fun _ => rfl)).trans (Nat.zero_mod _)
  | cons c xs ih =>
    unfold RosterProof.sum at *
    rw [List.reverse_cons,List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.foldl_cons,List.foldl_nil,mixSlope t pos,← Nat.mod_add_mod,ih,Nat.mul_comm _ c.raw]

theorem rosterVector (t : Tape) (s : Ledger) (ps : List Point)
    (miss : (s.lists (names ps)).isNone) (elig : eligible t ps) :
    (roster t s ps).2.1.v =
      (columns t ps).foldl (fun v a => mix t v a.vec a.raw) (fun _ => 0) := by
  simp only [Option.isNone_iff_eq_none] at miss
  simp only [roster,miss,elig,if_true,columns,List.foldl_map]
  generalize ps.zipIdx = xs
  suffices aux : ∀ a : Roster,
      (xs.foldl (fun (a : Roster) (P,i) =>
        let b := if i = 1 then 1 else t.weight (t.digest (names ps)) P.x%t.n
        let w := if P.x == t.Y 1 then unit 1 else P.v
        ⟨t.add a.Q (t.mul b P.x),mix t a.v w b,if P.x == t.Y 1 then b else a.alpha⟩) a).v =
      xs.foldl (fun v (P,i) => mix t v (if P.x == t.Y 1 then unit 1 else P.v)
        (if i = 1 then 1 else t.weight (t.digest (names ps)) P.x)) a.v by exact aux _
  induction xs with
  | nil => exact fun _ => rfl
  | cons pair xs ih =>
    obtain ⟨P,i⟩ := pair
    intro a
    rw [List.foldl_cons,List.foldl_cons,ih]
    congr 1
    funext c
    simp only [mix]
    split
    · rfl
    rw [← Nat.add_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod]
end Audit.Finite.Rows.RosterProof
