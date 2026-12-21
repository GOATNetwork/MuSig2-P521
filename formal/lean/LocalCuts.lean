import Transaction
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive RosterLog
variable {u : Budget}

def listClass (z : Result) := (z.tag == .hashW,addsList z.tag)

set_option maxHeartbeats 2000000 in
theorem listClassEq (t t' : Tape) (st : DriverState) (i : Input u) :
    listClass (answer t st i) = listClass (answer t' st i) := by
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' first | rfl | split

theorem digestFrozen (t : Tape) (d : LKey → Nat) (q : Address)
    (st : DriverState) (i : Input u) : Frozen .digest q t {t with digest := d} st i := by
  have h := listClassEq t {t with digest := d} st i
  simp only [listClass,Prod.mk.injEq] at h
  refine ⟨?_,h.2,rfl⟩
  simpa using congrArg (fun b => b = true) h.1

theorem bindingShape (t : Tape) (f : BKey → Nat) (s : Ledger) (U V Q m) :
    (binding {t with binding := f} s U V Q m).2.2 = (binding t s U V Q m).2.2 := by
  cases e : s.bindings (U.x,V.x,Q,m) <;> simp [binding,e]

def bindClass (z : Result) := (z.nested,addsBind z.tag,z.tag == .hashB,z.tag == .hashC)

set_option maxHeartbeats 2000000 in
theorem bindClassEq (t : Tape) (f : BKey → Nat) (st : DriverState) (i : Input u) :
    bindClass (answer {t with binding := f} st i) = bindClass (answer t st i) := by
  have reg (db ps) : roster {t with binding := f} db ps = roster t db ps := rfl
  have elig (ps) : eligible {t with binding := f} ps = eligible t ps := rfl
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only [reg,elig,bindClass,bindingShape]
  all_goals repeat' first | rfl | split

theorem bindingFrozen (t : Tape) (f : BKey → Nat) (q : Address)
    (st : DriverState) (i : Input u) (fresh : (answer t st i).nested = true) :
    Frozen .binding q t {t with binding := f} st i := by
  have h := bindClassEq t f st i
  have l := listClassEq {t with binding := f} t st i
  simp only [bindClass,Prod.mk.injEq] at h
  simp only [listClass,Prod.mk.injEq] at l
  have le : (answer t st i).nested.toNat ≤ addsBind (answer t st i).tag :=
    (casesOK t st.db st.live st.count.x.starts st.count.x.delivered i.port i.arg).2.2
  have b : addsBind (answer t st i).tag = 1 := by
    rw [fresh] at le
    cases e : (answer t st i).tag <;> simp [e,addsBind,transition,Bool.toNat] at le ⊢
  refine ⟨fresh,h.1.trans fresh,b,h.2.1.trans b,?_,?_,rfl,rfl⟩
  · intro book
    unfold Binding.register
    rw [l.2]
    rfl
  · have eqB := congrArg (fun v => v = true) h.2.2.1
    have eqC := congrArg (fun v => v = true) h.2.2.2
    simp only [beq_iff_eq] at eqB eqC
    simp only [Binding.aggregate,eqB,eqC]
    rfl
