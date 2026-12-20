import Bridge
namespace Audit.Concrete
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
-- Cost of one trie traversal with a fixed number of word keys.
-- A counted header reserves 5 for initialization and 5 for a test,
-- then 5+5 for the increment and next test. Charge both hit/miss arms.
def walk (w arity : Nat) := 21+arity*(20+w*41)
theorem walkMono {w a : Nat} (h : a ≤ 4) : walk w a ≤ walk w 4 :=
 Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
-- Prefixes use one word per trie descent. The constants include the
-- initialization/final test and return, not a unit-time dictionary.
def internFee (w words : Nat) := 2*16 + words*(17+walk w 1)
def keyFee (p w : Nat) := 102+p*27+31+walk w 2
def rosterFee (p w keys : Nat) := 52 + keys*keyFee p w
def challengeFee (w : Nat) := 37+walk w 3
def bindingFee (p w : Nat) (fresh : Bool) :=
 (if fresh then 84+p*27 else 16) + walk w 4 +
   fresh.toNat*challengeFee w
-- Driver control blocks are charged by a prefix through the last
-- reachable row. This overcharges bypassed conditionals. The vector
-- loop is entered only on a valid output.
def driverFee (d : Nat) : Tag → Nat
 | .start => 38
 | .dead => 68
 | .hashL => 115
 | .hashW => 132
 | .hashB => 164
 | .hashC => 190
 | .before => 237
 | .after => 265
 | .share => 350
 | .outEarly => 373
 | .outFail => 406
 | .outWin => 411+10+d*28+23

def handlerFee (p w keys : Nat) (fresh : Bool) : Tag → Nat
 | .start | .dead => 0
 | .hashL => rosterFee p w keys
 | .hashW => 31 + walk w 2
 | .hashB => bindingFee p w fresh
 | .hashC => challengeFee w
 | .before | .outEarly => rosterFee p w keys + walk w 2
 | .after | .share => rosterFee p w keys + walk w 2 + bindingFee p w fresh
 | .outFail | .outWin => rosterFee p w keys + walk w 2 + challengeFee w
def requestFee (u : Budget) (a : Event) :=
 driverFee u.d a.tag + internFee u.w a.stream +
 handlerFee u.p u.w a.members a.freshBinding a.tag

theorem fullCharge (u : Budget) (x : Work) :
 fuel (charges u x) = x.x.q*(444+u.d*28)+ (2*x.x.q*16+x.x.stream*17) +
   (x.x.lists*52+x.keys*(102+u.p*27)) + x.weights*31+
   x.chals*37 + x.x.binds*(84+u.p*27) + x.paths*walk u.w 4 := by
 simp [fuel,charges,driver,intern,lists,bindings,trie,counted,one,row,walk]
 simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
 <;> omega

theorem feeCovered (u : Budget) (a : Event) :
 requestFee u a ≤ fuel (charges u (delta a)) := by
 rw [fullCharge]
 have h1 := Nat.mul_le_mul_left a.stream (walkMono (w:=u.w) (a:=1) (by decide))
 have h2 := Nat.mul_le_mul_left a.members (walkMono (w:=u.w) (a:=2) (by decide))
 have h3 := walkMono (w:=u.w) (a:=2) (by decide)
 have h4 := walkMono (w:=u.w) (a:=3) (by decide)
 cases ht : a.tag <;> cases hf : a.freshBinding <;>
    simp only [requestFee,driverFee,handlerFee,internFee,rosterFee,keyFee,
      bindingFee,challengeFee,Work.paths,Work.chals,Work.weights,delta,ht,hf,
      transition,show true.toNat = 1 by rfl,show false.toNat = 0 by rfl,ite_true,ite_false,Bool.false_eq_true,
      Nat.mul_add,Nat.add_mul,Nat.zero_mul,Nat.one_mul,Nat.add_zero] <;> omega

theorem initCost (d : Nat) : fuel (init d) = 57+d*25 := by
 simp [fuel,init,counted,one,row]; omega
end Audit.Concrete
