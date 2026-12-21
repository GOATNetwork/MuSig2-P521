import Slots
namespace Audit.Finite
open Audit.Concrete
variable {u : Budget}

structure History where
  digests : List Nat := []
-- Keep digest fields canonical even on auxiliary tables outside the
-- sampled support. This is the identity on the typed 512-bit domain.
  weights : List Nat := []
  checks : List Comparison := []

def record (t : Tape) (st : DriverState) (i : Input u) (tag : Tag) (h : History) :=
  let ps := i.arg.ps
  let k := names ps
  if tag = .hashW then {h with weights := (i.arg.k % 2^512) :: h.weights}
  else if addsList tag = 1 ∧ eligible t ps ∧ (st.db.lists k).isNone then
    let d := t.digest k
    {h with digests := (d % 2^512) :: h.digests, checks := h.checks ++ ((h.digests ++ h.weights).map fun v => ⟨d,v,.digest k⟩)}
  else h

def ValidHistory (h : History) (st : DriverState) :=
  let d := st.count.x.lists
  let w := st.count.x.hw
  h.digests.length ≤ d ∧ h.weights.length ≤ w ∧
    h.checks.length ≤ d*(d-1)/2 + d*w

theorem recordOK (t : Tape) (st : DriverState) (i : Input u) (z : Result)
    (h : History) (v : ValidHistory h st) :
    ValidHistory (record t st i z.tag h) (update st i z) := by
  have a : (update st i z).count.x.lists = st.count.x.lists + addsList z.tag ∧
      (update st i z).count.x.hw = st.count.x.hw + (if z.tag = .hashW then 1 else 0) := by
    simp only [update,advance,event]
    cases z.tag <;> exact ⟨rfl,rfl⟩
  have step (d : Nat) : (d+1)*(d+1-1)/2 = d*(d-1)/2+d := by
    cases d with
    | zero => rfl
    | succ d =>
      simp only [Nat.add_sub_cancel,Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
  simp only [ValidHistory,a.1,a.2] at *
  by_cases w : z.tag = .hashW
  · simp only [record,w,if_true,addsList,transition,List.length_cons,Nat.mul_add,Nat.add_zero,Nat.mul_one]
    omega
  simp only [record,if_neg w,Nat.add_zero]
  by_cases l : addsList z.tag = 1
  · rw [l,step,Nat.add_mul,Nat.one_mul]
    split <;> (try simp only [List.length_append,List.length_map,List.length_cons]) <;> omega
  · have zero : addsList z.tag = 0 := by
      cases e : z.tag <;> simp [e,addsList,transition] at l ⊢
    simpa [zero] using v

def collect (t : Tape) : List (Input u) → DriverState → History → History
  | [], _, h => h
  | i::is, st, h =>
    let next := if st.count.x.out = 0 then record t st i (answer t st i).tag h else h
    collect t is (stepRequest t st i) next

theorem collectOK (t : Tape) (xs : List (Input u)) (st : DriverState)
    (h : History) (v : ValidHistory h st) :
    ValidHistory (collect t xs st h) (xs.foldl (stepRequest t) st) := by
  induction xs generalizing st h with
  | nil => exact v
  | cons i is ih =>
    simp only [collect,List.foldl_cons]
    apply ih
    unfold stepRequest
    split
    · exact recordOK _ _ _ _ _ v
    · exact v

def digestLog (x : Path u) := (collect x.tape (selected x) {} {}).checks
theorem digestFits (x : Path u) : (digestLog x).length ≤ slots .digest (sizes x) :=
  (collectOK x.tape (selected x) {} {} (by unfold ValidHistory; exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)).2.2
end Audit.Finite
