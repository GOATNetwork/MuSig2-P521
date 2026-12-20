import Prices
namespace Audit.Concrete
set_option maxHeartbeats 5000000
-- Encoded points, field elements, and canonical message words. The
-- arithmetic interface and oracle tapes are arbitrary total functions.
abbrev Msg := List Nat
abbrev Vec := Nat → Nat
structure Point where
 x : Nat
 v : Vec
def unit (i : Nat) : Vec := fun j => if j = i then 1 else 0
abbrev LKey := List Nat
abbrev BKey := Nat × Nat × Nat × Msg
abbrev CKey := Nat × Nat × Msg
structure Tape where
 n : Nat
 G : Nat
 add : Nat → Nat → Nat
 mul : Nat → Nat → Nat
 inv : Nat → Nat
 Y : Nat → Nat
 log : Nat → Nat
 digest : LKey → Nat
 weight : Nat → Nat → Nat
 binding : BKey → Nat
 challenge : CKey → Nat

structure Roster where
 Q : Nat
 v : Vec
 alpha : Nat
structure Record where
 R : Nat
 b : Nat
 c : Nat
abbrev Matrix := Nat → Nat → Nat
structure Ledger where
 lists : LKey → Option Roster := fun _ => none
 bindings : BKey → Option Record := fun _ => none
 first : CKey → Option Vec := fun _ => none
 sent : LKey → Msg → Bool := fun _ _ => false
 F : Matrix := fun _ _ => 0

def put {α β} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
 fun j => if j = k then v else f j

def names (ps : List Point) := ps.map Point.x
def eligible (t : Tape) (ps : List Point) := (names ps).contains (t.Y 1)
def roster (t : Tape) (s : Ledger) (ps : List Point) : Ledger × Roster × Nat :=
 let key := names ps
 match s.lists key with
 | some l => (s,l,0)
 | none =>
   let h := t.digest key
   let l := if eligible t ps then
     ps.zipIdx.foldl (fun (a : Roster) (P,i) =>
       let u := if i = 1 then 1 else t.weight h P.x % t.n
       let honest := P.x == t.Y 1
       let z := if honest then unit 1 else P.v
       ⟨t.add a.Q (t.mul u P.x),fun j => (a.v j + u*z j)%t.n,
         if honest then u else a.alpha⟩) ⟨0,fun _ => 0,0⟩
     else ⟨0,fun _ => 0,0⟩
   ({s with lists := put s.lists key (some l)},l,ps.length)

def challenge (t : Tape) (s : Ledger) (R : Point) (Q : Nat) (m : Msg) :
 Ledger × Nat × Vec :=
 let key := (R.x,Q,m)
 let c := t.challenge key
 match s.first key with
 | some w => (s,c,w)
 | none => ({s with first := put s.first key (some R.v)},c,R.v)

def binding (t : Tape) (s : Ledger) (U V : Point) (Q : Nat) (m : Msg) :
 Ledger × Record × Bool :=
 let key := (U.x,V.x,Q,m)
 match s.bindings key with
 | some z => (s,z,false)
 | none =>
   let b := t.binding key % t.n
   let R : Point := ⟨t.add U.x (t.mul b V.x),fun j => (U.v j + b*V.v j)%t.n⟩
   let (s',c,_) := challenge t s R Q m
   let z : Record := ⟨R.x,b,c⟩
   ({s' with bindings := put s'.bindings key (some z)},z,true)
theorem rosterSize (t s ps) : (roster t s ps).2.2 ≤ ps.length := by
 cases h : s.lists (names ps) <;> simp [roster, h]

structure Packet (u : Budget) where
 ps : List Point := []
 size : ps.length ≤ u.N
 m : Msg := []
 U : Point := ⟨0,unit 0⟩
 V : Point := ⟨0,unit 0⟩
 Q : Nat := 0
 k : Nat := 0
 sig : Nat := 0
inductive Port where
 | start | finish | list | weight | bind | chal | output
 deriving DecidableEq, Repr
inductive Answer where
 | error | word (v : Nat) | pair (k U V : Nat) | win | lose

-- No input tag specifies the result of a finish or cache hit.
structure Result where
 tag : Tag
 ledger : Ledger
 answer : Answer
 keys : Nat := 0
 nested : Bool := false

def oracleShare (t : Tape) (i b e : Nat) :=
 t.log (t.add (t.add (t.Y i) (t.mul b (t.Y (i+1)))) (t.mul e (t.Y 1)))

def dispatchWith (share : Nat → Nat → Nat → Nat) {u : Budget} (t : Tape) (s : Ledger) (live : List Nat)
 (a r : Nat) (port : Port) (q : Packet u) : Result :=
 let ps := q.ps
 let m := q.m
 let key := names ps
 match port with
 | .start => ⟨.start,s,.pair (a+1) (t.Y (2*a+2)) (t.Y (2*a+3)),0,false⟩
 | .list =>
   let (s',_,k) := roster t s ps
   ⟨.hashL,s',.word (t.digest key),k,false⟩
 | .weight => ⟨.hashW,s,.word (t.weight q.k q.Q),0,false⟩
 | .bind =>
   let (s',_,b) := binding t s q.U q.V q.Q m
   ⟨.hashB,s',.word (t.binding (q.U.x,q.V.x,q.Q,m)),0,b⟩
 | .chal =>
   let (s',c,_) := challenge t s q.U q.Q m
   ⟨.hashC,s',.word c,0,false⟩
 | .finish =>
   if q.k ∉ live then ⟨.dead,s,.error,0,false⟩ else
   let (s',l,k) := roster t s ps
   if !eligible t ps || l.Q == 0 || q.U.x == 0 || q.V.x == 0 then
     ⟨.before,s',.error,k,false⟩
   else
     let (s'',z,fresh) := binding t s' q.U q.V l.Q m
     if z.R = 0 then ⟨.after,s'',.error,k,fresh⟩ else
     let i := 2*q.k
     let e := (l.alpha*z.c)%t.n
     let y := share i z.b e
     let row := fun j => if j = 1 then e else if j = i then 1 else
       if j = i+1 then z.b else if j = u.p then y else 0
     let s3 := {s'' with F := put s''.F (r+1) row, sent := put s''.sent key (put (s''.sent key) m true)}
     ⟨.share,s3,.word y,k,fresh⟩
 | .output =>
   let (s',l,k) := roster t s ps
   if !eligible t ps || l.Q == 0 || q.U.x == 0 || s'.sent key m then
     ⟨.outEarly,s',.lose,k,false⟩
   else
     let (s'',c,w) := challenge t s' q.U l.Q m
     if t.mul q.sig t.G != t.add q.U.x (t.mul c l.Q) then
       ⟨.outFail,s'',.lose,k,false⟩
     else
       let row := fun j => if j = u.p then (q.sig+t.n-(w 0+c*l.v 0)%t.n)%t.n
                            else (w j+c*l.v j)%t.n
       ⟨.outWin,{s'' with F := put s''.F (r+1) row},.win,k,false⟩
def dispatch {u : Budget} (t : Tape) (s : Ledger) (live : List Nat)
 (a r : Nat) (port : Port) (q : Packet u) : Result :=
 dispatchWith (oracleShare t) t s live a r port q
end Audit.Concrete
