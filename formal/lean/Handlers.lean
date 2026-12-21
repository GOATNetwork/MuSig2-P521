import Tables
namespace Audit.Exact
open Concrete
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
inductive Reply (w : Nat) where
 | error | word (v : Cell w) | pair (k U V : Cell w) | win | lose
def send (w : Nat) : Answer → Reply w
 | .error => .error
 | .word v => .word (enc w v)
 | .pair k p q => .pair (enc w k) (enc w p) (enc w q)
 | .win => .win
 | .lose => .lose
def receive {w} : Reply w → Answer
 | .error => .error
 | .word v => .word (val v)
 | .pair k p q => .pair (val k) (val p) (val q)
 | .win => .win
 | .lose => .lose
theorem roundTrip {w} (h : 1 < 2^w) (a) : receive (send w a) = a := by
 cases a <;> simp [send,receive,unpack h]
structure Bus (w : Nat) where
 tag : Tag
 heap : Bank w
 reply : Reply w
 members : Nat
 fresh : Bool

def image (w : Nat) (z : Result) : Bus w :=
 ⟨z.tag,store w z.ledger,send w z.answer,z.keys,z.nested⟩

-- A typed instruction port. All reads below use the target store.
def issue {u : Budget} (t : Tape) (s : Bank u.w) (live : List (Cell u.w))
 (next shares : Cell u.w) (port : Port) (q : Packet u) : Bus u.w :=
 let a := val next
 let r := val shares
 let ps := q.ps
 let m := q.m
 let key := names ps
 match port with
 | .start => ⟨.start,s,.pair (enc u.w (a+1)) (enc u.w (t.Y (2*a+2))) (enc u.w (t.Y (2*a+3))),0,false⟩
 | .list =>
   let (b,_,k) := lookupList t s ps
   ⟨.hashL,b,.word (enc u.w (t.digest key)),k,false⟩
 | .weight => ⟨.hashW,s,.word (enc u.w (t.weight q.k q.Q)),0,false⟩
 | .bind =>
   let (b,_,fresh) := lookupB t s q.U q.V q.Q m
   ⟨.hashB,b,.word (enc u.w (t.binding (q.U.x,q.V.x,q.Q,m))),0,fresh⟩
 | .chal =>
   let (b,c,_) := lookupC t s q.U q.Q m
   ⟨.hashC,b,.word (enc u.w c),0,false⟩
 | .finish =>
   if q.k ∉ live.map val then ⟨.dead,s,.error,0,false⟩ else
   let (b,l,k) := lookupList t s ps
   if !eligible t ps || l.Q == 0 || q.U.x == 0 || q.V.x == 0 then
     ⟨.before,b,.error,k,false⟩
   else
     let (c,z,fresh) := lookupB t b q.U q.V l.Q m
     if z.R = 0 then ⟨.after,c,.error,k,fresh⟩ else
     let i := 2*q.k
     let e := (l.alpha*z.c)%t.n
     let P := t.add (t.add (t.Y i) (t.mul z.b (t.Y (i+1)))) (t.mul e (t.Y 1))
     let y := t.log P
     let coeff := fun j => if j = 1 then e else if j = i then 1 else
       if j = i+1 then z.b else if j = u.p then y else 0
     ⟨.share,mark (writeRow c (r+1) coeff) key m,.word (enc u.w y),k,fresh⟩
 | .output =>
   let (b,l,k) := lookupList t s ps
   if !eligible t ps || l.Q == 0 || q.U.x == 0 || b.used key m then
     ⟨.outEarly,b,.lose,k,false⟩
   else
     let (c,v,w) := lookupC t b q.U l.Q m
     if t.mul q.sig t.G != t.add q.U.x (t.mul v l.Q) then
       ⟨.outFail,c,.lose,k,false⟩
     else
       let coeff := fun j => if j = u.p then (q.sig+t.n-(w 0+v*l.v 0)%t.n)%t.n
                            else (w j+v*l.v j)%t.n
       ⟨.outWin,writeRow c (r+1) coeff,.win,k,false⟩

theorem issueOK {u} (t l live a r port) (q : Packet u) :
 issue t (store u.w l) (packList u.w live) (enc u.w a) (enc u.w r) port q =
 image u.w (dispatch t l live a r port q) := by
 have h := radix u
 cases port <;>
   simp only [issue,dispatch,dispatchWith,oracleShare,readList h,unpack h,listOK h,bindOK h,chalOK h,lift3]
 all_goals
   repeat' split
 all_goals
   simp only [image,send,rowOK,markOK] <;> first | rfl | simp_all [store]
#print axioms issueOK
end Audit.Exact
