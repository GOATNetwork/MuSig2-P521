import ScanRows
import Views
import FinalCheck
namespace Audit.Finite.Rows
open Audit.Concrete
set_option maxHeartbeats 2000000

def mix (t : Tape) (a b : Vec) (m : Nat) : Vec :=
  fun j => (a j + m*b j)%t.n

def Represents (t : Tape) (d P : Nat) (v : Vec) :=
  (v 0 + dot t v d)%t.n = t.log P

theorem dotMix (t : Tape) (d : Nat) (a b : Vec) (m : Nat) :
    dot t (mix t a b m) d = (dot t a d + dot t b d*m)%t.n := by
  have e (j) : (a j + b j*m%t.n)%t.n = mix t a b m j%t.n := by
    simp [mix,Nat.add_mod_mod,Nat.mul_comm m]
  rw [← addDot t a (fun j => b j*m%t.n) _ e d,scale,Nat.add_mod_mod]

theorem mixRep {t : Tape} {d P Q : Nat} {a b : Vec} (s : Secrets t)
    (x : Represents t d P a) (y : Represents t d Q b) (m : Nat) :
    Represents t d (t.add P (t.mul m Q)) (mix t a b m) := by
  unfold Represents at *
  rw [s.add,s.mul,← x,← y,dotMix]
  unfold mix
  rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_add_add_comm,Nat.mul_comm (dot t b d),
    ← Nat.mul_add,Nat.mod_add_mod,Nat.add_mod_mod]
  rw [← Nat.add_mod_mod _ (m*(b 0+dot t b d)),← Nat.mul_mod_mod m,Nat.add_mod_mod]

theorem dotExt (t : Tape) (d : Nat) (a b : Vec)
    (eq : ∀ j, 0 < j → j ≤ d → a j%t.n = b j%t.n) : dot t a d = dot t b d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [dot,dot,ih (fun j p l => eq j p (by omega))]
    exact addCong _ _ _ _ _ rfl (mulCong _ _ _ _ (eq _ (by omega) (by omega)))

def outRow (t : Tape) (d sig : Nat) (z : Vec) :=
  fun j => if j = d+1 then (sig+t.n-z 0%t.n)%t.n else z j

theorem outputGood {t : Tape} {d P Q sig : Nat} {a b : Vec} (s : Secrets t)
    (f : Field t d) (gen : t.log t.G = 1)
    (x : Represents t d P a) (y : Represents t d Q b) (c : Nat)
    (eq : t.mul sig t.G = t.add P (t.mul c Q)) :
    Good t d (outRow t d sig (mix t a b c)) := by
  let z := mix t a b c
  have pos := Nat.lt_trans Nat.zero_lt_one f.one
  have rep := mixRep s x y c
  unfold Represents at rep
  rw [← eq,s.mul,gen,Nat.mul_one,Nat.add_comm] at rep
  have sub : ((sig+t.n-z 0%t.n)%t.n + z 0)%t.n = sig%t.n := by
    have lt := Nat.mod_lt (z 0) pos
    rw [Nat.mod_add_mod,← Nat.add_mod_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right]
  constructor
  · unfold Valid
    rw [dotExt t _ _ z (fun j _ l => by simp [outRow,z,show j ≠ d+1 by omega])]
    have h := cancel _ _ _ _ pos (rep.trans sub.symm)
    have red : dot t z d%t.n = dot t z d := by cases d <;> simp [dot]
    change dot t z d%t.n = _ at h
    rw [red] at h
    simpa [outRow,z] using h
  · intro j _ _
    unfold outRow mix; split <;> exact Nat.mod_lt _ pos

def deliveredRow (t : Tape) (d i b e : Nat) :=
  fun j => if j = 1 then e else if j = i then 1 else if j = i+1 then b else
    if j = d+1 then oracleShare t i b e else 0

theorem shareGood {t : Tape} {d i b e : Nat} (s : Secrets t)
    (f : Field t d) (lo : 1 < i) (hi : i+1 ≤ d) (eb : e < t.n) (bb : b < t.n) :
    Good t d (deliveredRow t d i b e) := by
  have pos := Nat.lt_trans Nat.zero_lt_one f.one
  have one := f.one
  let a := mix t (unit i) (unit (i+1)) b
  have base (k : Nat) (pk : 0 < k) (lk : k ≤ d) : dot t (unit k) d = t.log (t.Y k) := by
    rw [basisDot t _ k d pk (fun _ _ _ => rfl),if_pos lk,Nat.mod_eq_of_lt (f.logs k pk lk)]
  constructor
  · unfold Valid
    rw [dotExt t _ _ (mix t a (unit 1) e) (by
      intro j _ l
      simp only [deliveredRow,mix,a,unit]
      repeat' split
      all_goals first | omega | simp [Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt bb,Nat.mod_eq_of_lt eb])]
    rw [dotMix]; unfold a
    rw [dotMix,base i (by omega) (by omega),base (i+1) (by omega) hi,base 1 (by omega) (by omega)]
    simp [deliveredRow,show d+1 ≠ 1 by omega,show d+1 ≠ i by omega,show d+1 ≠ i+1 by omega,
      oracleShare,s.add,s.mul,Nat.mul_comm b,Nat.mul_comm e,Nat.add_mod_mod]
  · intro j _ _
    have bound : oracleShare t i b e < t.n := by unfold oracleShare; rw [s.add]; exact Nat.mod_lt _ pos
    unfold deliveredRow; repeat' split
    all_goals omega
end Audit.Finite.Rows
