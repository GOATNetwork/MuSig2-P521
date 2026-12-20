import Completion
namespace Audit.Concrete

set_option maxHeartbeats 4000000

-- A trace is a fixed tape and the chronological list of typed requests.
-- Any suffix after an output is ignored by stepRequest. An identity draw
-- aborts before dispatch, after all draws have been reserved.
structure Path (u : Budget) where
 tape : Tape
 input : List (Input u)
 time : Nat

def identity {u} (x : Path u) :=
 (List.range u.d).any (fun i => x.tape.Y (i+1) == 0)
def selected {u} (x : Path u) := if identity x then [] else x.input
def replay {u} (x : Path u) := process x.tape (selected x)
def accepted {u} (x : Path u) := u.Fits (replay x).count.x
def outcome {u} (x : Path u) := terminalRun u x.tape (replay x)

def transcriptCost {u} (x : Path u) :=
 let s := replay x
 let f := outcome x
 let pre := if identity x then 50+u.d*25 else 57+u.d*25
 let post := if s.win then endFee u.p else 0
 let transfers := s.count.x.words + u.d + f.emitted +
      (s.count.x.delivered+f.extra)*(u.p+2)
 x.time+1462+pre+s.ticks+post+transfers

theorem lemma7_concrete {u} (x : Path u) (ok : accepted x) :
 transcriptCost x ≤ x.time+overhead u := by
 have m : Meter u (replay x) := metered _ _
 have valid : Valid u (replay x).count :=
   ⟨m.reach.tr,ok,m.reach.keys,m.reach.nested⟩
 have tt : Finish u (replay x).count (outcome x).extra (outcome x).emitted :=
   terminalShape u x.tape (replay x)
 have h0 := transport valid tt
 have h1 := raw _ _ valid
 rw [combine] at h1
 have h2 := staticLE (init u.d)
 rw [initCost] at h2
 have h3 := staticLE (solve u.p)
 rw [endPrice] at h3
 have h4 := m.charge
 unfold wire at h0
 unfold transcriptCost overhead
 dsimp only
 split <;> split <;> omega
#print axioms lemma7_concrete
end Audit.Concrete
