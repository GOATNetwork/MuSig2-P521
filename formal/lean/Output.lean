import Eliminate
namespace Audit.Exact
open Concrete
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

structure Halt (w : Nat) where
 extra : Cell w
 payload : Option (List (Cell w))

def haltImage (w : Nat) (z : Terminal) : Halt w :=
 ⟨enc w z.extra,z.result.map (packList w)⟩

def finish {u : Budget} (t : Tape) (f : Frame u) : Halt u.w :=
 if f.pc = .rank then
   let r := val f.shares
   let a := eliminate t (r+1) f.bank.mat u.d
   if val a.height = r+1 then
     let b := eliminate t u.d (extend u t r f.bank.mat a.gaps) u.d
     ⟨enc u.w a.gaps.length, if val b.height = u.d then
        some ((List.range u.d).map (fun i => b.mem (i+1) u.p)) else none⟩
   else ⟨enc u.w 0,none⟩
 else ⟨enc u.w 0,none⟩

def Closed (s : DriverState) := s.win = true → s.count.x.out ≠ 0
theorem closedStep {u} (s : DriverState) (i : Input u) (t : Tape)
 (hs : Closed s) : Closed (stepRequest t s i) := by
 unfold stepRequest
 split
 · generalize answer t s i = z
   cases hz : z.tag <;> simp [Closed,update,event,hz,advance,transition]
 · exact hs
theorem closedRun {u} (t : Tape) (xs : List (Input u)) : Closed (process t xs) := by
 suffices ∀ s, Closed s → Closed (xs.foldl (stepRequest t) s) from
   this {} (by simp [Closed])
 induction xs with
 | nil => exact fun _ h => h
 | cons i xs ih => exact fun s hs => ih _ (closedStep s i t hs)
theorem finalPC (s : DriverState) (hs : Closed s) :
 pcOf s = .rank ↔ s.win = true := by
 unfold Closed at hs
 cases h : s.win <;> simp [pcOf,h] at *
 all_goals first | assumption | (split <;> simp_all)

theorem finishOK (u : Budget) (t : Tape) (s : DriverState) (hs : Closed s) :
 finish t (encode u s) = haltImage u.w (terminalRun u t s) := by
 have h := radix u
 have hF : (encode u s).bank.mat = matrix u.w s.db.F := rfl
 have hr : val (encode u s).shares = s.count.x.delivered := unpack h _
 have hp : (encode u s).pc = .rank ↔ s.win = true := finalPC s hs
 unfold finish terminalRun
 simp only [hp,hr,hF,scanOK h]
 by_cases hw : s.win = true
 · simp only [hw,if_true]
   have hg (a : PivotState) : (packed u.w a).gaps = packList u.w a.missing := rfl
   have hh (a : PivotState) : val (packed u.w a).height = a.h := unpack h _
   simp only [hh,hg,extendOK,scanOK h]
   split
   · split <;> simp [haltImage,packList,packed,matrix,packV,Function.comp_def]
   · rfl
 · simp only [hw,if_false]; rfl

def boot {u} (x : Path u) :=
 if (List.range u.d).any (fun j => val (enc u.w (x.tape.Y (j+1))) == 0)
 then entry u else drive x.tape x.input

theorem bootOK {u} (x : Path u) : boot x = encode u (replay x) := by
 simp only [boot,unpack (radix u),replay,selected,Concrete.identity,driveOK,entryOK]
 split <;> rfl

def output {u} (x : Path u) := finish x.tape (boot x)
theorem outputOK {u} (x : Path u) :
 output x = haltImage u.w (outcome x) := by
 unfold output; rw [bootOK]; exact finishOK u x.tape (replay x) (closedRun _ _)

def decodeOutput {u} (x : Path u) := (output x).payload.map (List.map val)
theorem dataOK {u} (x : Path u) : decodeOutput x = (outcome x).result := by
 rw [decodeOutput,outputOK]
 cases he : (outcome x).result <;> simp [haltImage,he,readList (radix u)]

theorem repliesOK {u} (x : Path u) :
 (boot x).replies.map receive = (replay x).answers := by
 rw [bootOK]
 simp [encode,Function.comp_def,roundTrip (radix u)]
#print axioms dataOK
end Audit.Exact
