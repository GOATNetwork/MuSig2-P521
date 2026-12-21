import ChallengeLocal
import SessionSum
namespace Audit.Finite.Rows.Sessions
open Audit.Concrete
variable {u : Budget}
set_option maxHeartbeats 3000000

def NewRead (old : CKey → Option Vec) (q : CKey) (v : Vec)
    (key : CKey) (nonce : Vec) :=
  old q = some v ∨ (old q = none ∧ key = q ∧ nonce = v)

theorem directRead (t s R Q m q v)
    (h : (challenge t s R Q m).1.first q = some v) :
    NewRead s.first q v (R.x,Q,m) R.v := by
  unfold challenge at h
  dsimp only at h
  split at h
  · exact .inl h
  · rename_i miss
    simp only [put] at h
    split at h
    · rename_i eq; subst q; exact .inr ⟨miss,rfl,Option.some.inj h⟩
    exact .inl h

def innerVec (t : Tape) (U V : Point) (Q : Nat) (m : Msg) : Vec :=
  fun j => (U.v j + (t.binding (U.x,V.x,Q,m)%t.n)*V.v j)%t.n

theorem bindingRead (t s U V Q m q v)
    (h : (binding t s U V Q m).1.first q = some v) :
    s.first q = some v ∨ ((binding t s U V Q m).2.2 = true ∧ s.first q = none ∧
      Selection.induced t U V Q m = q ∧ innerVec t U V Q m = v) := by
  unfold binding at *
  dsimp only at *
  split at h
  · exact .inl h
  · rename_i miss
    have read := directRead t s ⟨(Selection.induced t U V Q m).1,innerVec t U V Q m⟩ Q m q v h
    rcases read with old|new
    · exact .inl old
    · exact .inr ⟨rfl,new⟩

theorem originStep (t : Tape) (st : DriverState) (i : Input u) (h : Challenge.History)
    (q : CKey) (v : Vec) :
    let z := answer t st i
    let p := Challenge.prepare t st i z h
    z.ledger.first q = some v →
      st.db.first q = some v ∨
        (Challenge.active st z p = true ∧ p.key = q ∧ p.nonce = v) := by
  let P := fun z : Result =>
    let p := Challenge.prepare t st i z h
    z.ledger.first q = some v →
      st.db.first q = some v ∨
        (Challenge.active st z p = true ∧ p.key = q ∧ p.nonce = v)
  change P (answer t st i)
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals simp only [P,Challenge.active,Challenge.prepare,Binding.aggregate,
    Binding.direct,addsBind,transition]
  all_goals try exact fun e => .inl e
  all_goals try simp [Selection.rosterC]
  all_goals
    intro e
    first
    | have read := directRead t _ i.arg.U _ i.arg.m q v (by simpa using e)
      unfold NewRead at read
      try simp only [Selection.rosterC] at read
      rcases read with old|⟨miss,eq,vec⟩
      · exact .inl old
      · simp [eq,miss,vec]
    | have read := bindingRead t _ i.arg.U i.arg.V _ i.arg.m q v (by simpa using e)
      try rw [Selection.rosterC] at read
      rcases read with old|⟨fresh,miss,eq,vec⟩
      · exact .inl old
      · unfold Selection.induced at eq
        unfold innerVec at vec
        simp [fresh,eq,miss,vec]
end Audit.Finite.Rows.Sessions
