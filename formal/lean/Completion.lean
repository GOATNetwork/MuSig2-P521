import Chronology
namespace Audit.Concrete
set_option maxHeartbeats 4000000
-- One-based pivoting. Matrix functions denote persistent arrays.
structure PivotState where
 A : Matrix
 h : Nat := 0
 missing : List Nat := []

def column (t : Tape) (r : Nat) (s : PivotState) (j : Nat) : PivotState :=
 let k := s.h+1
 let candidates := (List.range (r-s.h)).map (·+k)
 match candidates.find? (fun i => s.A i j != 0) with
 | none => {s with missing := j :: s.missing}
 | some i =>
   let swap := put (put s.A i (s.A k)) k (s.A i)
   let inv := t.inv (swap k j)
   let norm := fun c => (swap k c * inv)%t.n
   let next := fun l c => if l = k then norm c else
      (swap l c + t.n - (swap l j * norm c)%t.n)%t.n
   {s with A := next, h := k}

def scan (t : Tape) (r : Nat) (A : Matrix) (d : Nat) :=
 ((List.range d).map (·+1)).foldl (column t r) {A := A}
theorem scanShape (t r A d) :
 Sweep d (scan t r A d).h (scan t r A d).missing.length := by
 induction d with
 | zero => exact .init
 | succ d ih =>
   have h : scan t r A (d+1) = column t r (scan t r A d) (d+1) := by
     simp [scan,List.range_succ]
   rw [h]
   unfold column
   dsimp only
   split
   · exact .skip ih
   · exact .pivot ih

def complete (u : Budget) (t : Tape) (s : DriverState) (js : List Nat) : Matrix :=
 js.reverse.zipIdx.foldl (fun F (j,k) =>
  put F (s.count.x.delivered+2+k)
    (fun c => if c = u.p then t.log (t.Y j) else unit j c)) s.db.F

structure Terminal where
 extra : Nat
 emitted : Nat
 result : Option (List Nat)
def stop : Terminal := ⟨0,0,none⟩
def terminalRun (u : Budget) (t : Tape) (s : DriverState) : Terminal :=
 if s.win then
   let r := s.count.x.delivered+1
   let f := scan t r s.db.F u.d
   if f.h = r then
     let g := scan t u.d (complete u t s f.missing) u.d
     -- Reserve all output words even if the second check rejects.
     ⟨f.missing.length,u.d,if g.h = u.d then
       some ((List.range u.d).map (fun j => g.A (j+1) u.p)) else none⟩
   else stop
 else stop

theorem terminalShape (u t s) : Finish u s.count
 (terminalRun u t s).extra (terminalRun u t s).emitted := by
 unfold terminalRun
 split
 · dsimp only
   split
   · rename_i he
     have h := scanShape t (s.count.x.delivered+1) s.db.F u.d
     rw [he] at h
     exact .complete h
   · exact .abort
 · exact .abort

-- Fixed rectangular loop tariff: reserve a full p by p copy, p
-- candidate columns, p search tests per column, and p rows per update.
def passFee (p : Nat) :=
 let copy := 10+p*(20+p*19)
 let swap := 10+p*31
 let norm := 10+p*21
 let eliminate := 10+p*(33+p*26)
 let col := 10+5+p*19+17+swap+7+norm+eliminate
 let extend := 10+p*40
 10 + copy + 3 + (10+p*col) + 13 + extend

def endFee (p : Nat) := 10+2*passFee p+(10+p*15)+1
theorem endPrice (p) : fuel (solve p) = endFee p := by
 simp [fuel,solve,counted,one,row,endFee,passFee]
 simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
 <;> omega
end Audit.Concrete
