import Billing
namespace Audit.Concrete

set_option maxHeartbeats 4000000
structure DriverState where
 db : Ledger := {}
 live : List Nat := []
 count : Work := zero
 win : Bool := false
 answers : List Answer := []
 ticks : Nat := 0

structure Input (u : Budget) where
 port : Port
 arg : Packet u
 extra : Nat

-- Typed wire representation: the base word is the port tag. A point
-- carries p coordinates. List and message lengths each occupy one word.
-- extra is optional padding, not a substitute for required payload.
def overheadWords {u} (i : Input u) : Nat :=
 let n := i.arg.ps.length
 let k := u.p
 i.extra + match i.port with
 | .start => 3
 | .finish => 1+2+n*k+2*(1+k)+1
 | .list => 1+n*k+1
 | .weight => 1+(1+k)+1
 | .bind => 1+3*(1+k)+1
 | .chal => 1+2*(1+k)+1
 | .output => 2+n*k+(1+k)+1

def answer {u} (t : Tape) (s : DriverState) (i : Input u) :=
 dispatch t s.db s.live s.count.x.starts s.count.x.delivered i.port i.arg
def update {u} (s : DriverState) (i : Input u) (z : Result) : DriverState :=
 let a := event i.port i.arg (overheadWords i) z
 {db := z.ledger, live := mutate s.live s.count.x.starts i.arg.k z.tag,
  count := advance s.count a, win := z.tag == .outWin,
  answers := z.answer :: s.answers, ticks := s.ticks + requestFee u a}
def stepRequest {u} (t : Tape) (s : DriverState) (i : Input u) :=
 if s.count.x.out = 0 then update s i (answer t s i) else s
def process {u} (t : Tape) (xs : List (Input u)) :=
 xs.foldl (stepRequest t) ({} : DriverState)

-- The input transcript can be chosen arbitrarily, including adaptively.
-- No author-supplied event or enabledness proof is part of the input.
structure Meter (u : Budget) (s : DriverState) : Prop where
 reach : Reach u s.count
 live : s.count.x.live = s.live.length
 charge : s.ticks ≤ wc (charges u s.count)

theorem advanceMeter {u s} (h : Meter u s) (t : Tape) (q : Input u) :
 Meter u (stepRequest t s q) := by
 unfold stepRequest
 split
 · rename_i ha
   let z := answer t s q
   let a := event q.port q.arg (overheadWords q) z
   have he : Enabled u s.count a :=
     onStep (t:=t) (s:=s.db) (a:=s.count.x.starts) (r:=s.count.x.delivered)
       (b:=q.port) (q:=q.arg) (overheadWords q) ha h.live
   refine ⟨grow h.reach he, ?_, ?_⟩
   · exact liveStep (t:=t) (s:=s.db) (a:=s.count.x.starts)
       (r:=s.count.x.delivered) (b:=q.port) (q:=q.arg) (overheadWords q) h.live
   · change s.ticks+requestFee u a ≤ wc (charges u (advance s.count a))
     rw [additive]
     exact Nat.add_le_add h.charge (Nat.le_trans (feeCovered u a) (staticLE _))
 · exact h

theorem meterAll {u s} (h : Meter u s) (t : Tape) (xs : List (Input u)) :
 Meter u (xs.foldl (stepRequest t) s) := by
 induction xs generalizing s with
 | nil => exact h
 | cons q qs ih => exact ih (advanceMeter h t q)
theorem metered {u} (t : Tape) (xs : List (Input u)) : Meter u (process t xs) :=
 meterAll (s:={}) ⟨beginReach _,rfl,Nat.zero_le _⟩ t xs
end Audit.Concrete
