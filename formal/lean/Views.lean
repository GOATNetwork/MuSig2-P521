import Reduction
import Joint
namespace Audit.Finite
open Audit.Concrete
variable {u : Budget}

-- Ghost secrets belong to the real experiment only.
structure Secrets (t : Tape) where
  x : Nat → Nat
  opens : ∀ j, t.log (t.Y j) = x j
  add : ∀ P Q, t.log (t.add P Q) = (t.log P + t.log Q) % t.n
  mul : ∀ b P, t.log (t.mul b P) = (b * t.log P) % t.n

def scalarShare {t} (s : Secrets t) (i b e : Nat) :=
  ((s.x i + (b*s.x (i+1))%t.n)%t.n + (e*s.x 1)%t.n)%t.n

theorem shareEq {t} (s : Secrets t) : scalarShare s = oracleShare t := by
  funext i b e
  simp only [oracleShare,s.add,s.mul,s.opens,scalarShare]

abbrev Policy (u : Budget) := Nat → List Answer → Option (Input u)
def respond (t : Tape) (share : Nat → Nat → Nat → Nat)
    (st : DriverState) (i : Input u) :=
  if st.count.x.out = 0 then
    update st i (dispatchWith share t st.db st.live st.count.x.starts
      st.count.x.delivered i.port i.arg)
  else st

def play (t : Tape) (share : Nat → Nat → Nat → Nat) (ask : Policy u) :
    Nat → DriverState → List (Input u) × DriverState
  | 0, st => ([],st)
  | fuel+1, st =>
    if st.count.x.out = 0 then
      match ask (t.Y 1) st.answers with
      | none => ([],st)
      | some i =>
        let z := play t share ask fuel (respond t share st i)
        (i::z.1,z.2)
    else ([],st)

theorem playFold (t : Tape) (ask : Policy u) (fuel : Nat) (st : DriverState) :
    let z := play t (oracleShare t) ask fuel st
    z.2 = z.1.foldl (stepRequest t) st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    simp only [play]
    split
    · split
      · rfl
      · rename_i i _
        exact ih (respond t (oracleShare t) st i)
    · rfl

structure Trial (u : Budget) where
  t : Tape
  secret : Secrets t
  policy : Policy u
  fuel : Nat
  time : Nat

namespace Trial
def path (v : Trial u) : Path u :=
  ⟨v.t,(play v.t (oracleShare v.t) v.policy v.fuel {}).1,v.time⟩
def real (v : Trial u) :=
  (play v.t (scalarShare v.secret) v.policy v.fuel {}).2
theorem same (v : Trial u) : v.real = process v.t v.path.input := by
  unfold real
  rw [shareEq]
  exact playFold v.t v.policy v.fuel {}
theorem fullView (v : Trial u) (h : identity v.path = false) :
    v.real = replay v.path := by rw [replayEq _ h]; exact v.same
end Trial
end Audit.Finite
