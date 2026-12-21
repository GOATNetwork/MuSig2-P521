import Digest
namespace Audit.Finite.Binding
open Audit.Concrete
variable {u : Budget}

structure Row where
  key : CKey
  v : Vec
  c : Nat

structure Book where
  lists : List Roster := []
  residues : List Nat := []
  rows : List Row := []
  checks : List Comparison := []

def ratio (t : Tape) (a b : Nat) : Option Nat :=
  if b % t.n = 0 then none else some ((a * t.inv (b % t.n)) % t.n)

def rosterTargets (t : Tape) (s : Nat) (l : Roster) :=
  (List.range s).filterMap fun j => ratio t (l.v (2*j+3)) (l.v (2*j+2))

def oldTargets (t : Tape) (s : Nat) (ls : List Roster) (z : Row) :=
  match ls.find? (fun l => l.Q == z.key.2.1) with
  | none => []
  | some l => (List.range s).filterMap fun j =>
      let i := 2*j+2
      ratio t (z.v (i+1) + z.c*l.v (i+1)) (z.v i + z.c*l.v i)

def targets (t : Tape) (s : Nat) (h : Book) :=
  h.residues ++ h.lists.flatMap (rosterTargets t s) ++
    h.rows.flatMap (oldTargets t s h.lists)

theorem flatBound {X : Type} (xs : List X) (f : X → List Nat) (s : Nat)
    (one : ∀ x, (f x).length ≤ s) : (xs.flatMap f).length ≤ xs.length*s := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (one x)

theorem targetBound (t : Tape) (s : Nat) (h : Book) :
    (targets t s h).length ≤ h.residues.length+h.lists.length*s+h.rows.length*s := by
  simp only [targets,List.length_append]
  refine Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (flatBound _ _ _ ?_)) (flatBound _ _ _ ?_)
  · intro l
    unfold rosterTargets
    exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  · intro z
    unfold oldTargets
    split
    · exact Nat.zero_le _
    · exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

def bound (h : Book) (s d b c : Nat) : Prop :=
  h.lists.length ≤ d ∧ h.residues.length ≤ b ∧ h.rows.length ≤ c ∧
  h.checks.length ≤ b*(b+d*s+c*s)

theorem weaken {h s d b c D B C} (v : bound h s d b c)
    (hd : d ≤ D) (hb : b ≤ B) (hc : c ≤ C) : bound h s D B C :=
  ⟨Nat.le_trans v.1 hd,Nat.le_trans v.2.1 hb,Nat.le_trans v.2.2.1 hc,
    Nat.le_trans v.2.2.2 (Nat.mul_le_mul hb (Nat.add_le_add
      (Nat.add_le_add hb (Nat.mul_le_mul_right _ hd)) (Nat.mul_le_mul_right _ hc)))⟩

def install (t : Tape) (s raw : Nat) (key : BKey) (h : Book) : Book :=
  {h with residues := raw%t.n :: h.residues,
          checks := h.checks ++ (targets t s h).map (fun r => ⟨raw,r,.binding key⟩)}

theorem installed {h s d b c} (v : bound h s d b c) (t : Tape) (raw : Nat) (key : BKey) :
    bound (install t s raw key h) s d (b+1) c := by
  refine ⟨v.1,Nat.succ_le_succ v.2.1,v.2.2.1,?_⟩
  simp only [install,List.length_append,List.length_map]
  rw [Nat.succ_mul]
  have small := Nat.le_trans (targetBound t s h) (Nat.add_le_add
    (Nat.add_le_add v.2.1 (Nat.mul_le_mul_right s v.1)) (Nat.mul_le_mul_right s v.2.2.1))
  exact Nat.add_le_add (Nat.le_trans v.2.2.2 (Nat.mul_le_mul_left _ (by omega)))
    (Nat.le_trans small (by omega))

def remember (t : Tape) (db : Ledger) (key : CKey) (v : Vec) (h : Book) :=
  if (db.first key).isNone then
    {h with rows := ⟨key,v,t.challenge key⟩ :: h.rows}
  else h

theorem remembered {h s d b c} (v : bound h s d b c) (t db key vec) :
    bound (remember t db key vec h) s d b (c+1) := by
  have a := weaken v (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ c)
  unfold remember
  split
  · exact ⟨v.1,v.2.1,Nat.succ_le_succ v.2.2.1,a.2.2.2⟩
  · exact a

def register (t : Tape) (st : DriverState) (i : Input u) (tag : Tag) (h : Book) :=
  if addsList tag = 1 ∧ eligible t i.arg.ps ∧ (st.db.lists (names i.arg.ps)).isNone then
    {h with lists := (roster t st.db i.arg.ps).2.1 :: h.lists}
  else h

def aggregate (t : Tape) (st : DriverState) (i : Input u) (tag : Tag) :=
  if tag = .hashB ∨ tag = .hashC then i.arg.Q else (roster t st.db i.arg.ps).2.1.Q

def nested (t : Tape) (st : DriverState) (i : Input u) (Q : Nat) (h : Book) :=
  let q := i.arg
  let raw := t.binding (q.U.x,q.V.x,Q,q.m)
  let b := raw%t.n
  let R := t.add q.U.x (t.mul b q.V.x)
  let vec := fun j => (q.U.v j + b*q.V.v j)%t.n
  remember t st.db (R,Q,q.m) vec (install t u.s raw (q.U.x,q.V.x,Q,q.m) h)

-- A fresh nested address enters the next snapshot only. An old
-- address remains in the frozen target set even on a nested hit.
theorem snapshot (t : Tape) (st : DriverState) (i : Input u) (Q : Nat) (h : Book) :
    (nested t st i Q h).checks = h.checks ++ (targets t u.s h).map
      (fun r => ⟨t.binding (i.arg.U.x,i.arg.V.x,Q,i.arg.m),r,.binding (i.arg.U.x,i.arg.V.x,Q,i.arg.m)⟩) := by
  unfold nested remember
  dsimp only
  split <;> rfl

def direct (tag : Tag) := (transition {} tag 0 0).direct

def observe (t : Tape) (st : DriverState) (i : Input u) (z : Result) (h : Book) :=
  let g := register t st i z.tag h
  let Q := aggregate t st i z.tag
  if z.nested && addsBind z.tag == 1 then nested t st i Q g
  else if direct z.tag = 1 then remember t st.db (i.arg.U.x,Q,i.arg.m) i.arg.U.v g
  else g

def ok (u : Budget) (st : DriverState) (h : Book) :=
  bound h u.s st.count.x.lists st.count.x.binds st.count.chals

theorem observed (t : Tape) (st : DriverState) (i : Input u) (z : Result)
    (h : Book) (v : ok u st h) : ok u (update st i z) (observe t st i z h) := by
  have eq : (update st i z).count.x.lists = st.count.x.lists + addsList z.tag ∧
      (update st i z).count.x.binds = st.count.x.binds + addsBind z.tag ∧
      (update st i z).count.chals = st.count.chals + direct z.tag + z.nested.toNat := by
    simp only [update,advance,event,Work.chals]
    cases z.tag <;> simp [transition,addsList,addsBind,direct] <;> omega
  unfold ok at *
  rw [eq.1,eq.2.1,eq.2.2]
  have reg : bound (register t st i z.tag h) u.s (st.count.x.lists + addsList z.tag)
      st.count.x.binds st.count.chals := by
    have a := weaken v (Nat.le_add_right _ (addsList z.tag)) (Nat.le_refl _) (Nat.le_refl _)
    unfold register
    split
    · rename_i he
      refine ⟨?_,a.2⟩
      simp only [List.length_cons,he.1]
      exact Nat.succ_le_succ v.1
    · exact a
  simp only [observe]
  split
  · rename_i he
    simp only [Bool.and_eq_true,beq_iff_eq] at he
    unfold nested
    apply weaken (remembered (installed reg _ _ _) _ _ _ _) (Nat.le_refl _)
    · simp [he.2]
    · rw [he.1]; simp [Bool.toNat]
  · split
    · rename_i he
      exact weaken (remembered reg _ _ _ _) (Nat.le_refl _) (Nat.le_add_right _ _) (by omega)
    · exact weaken reg (Nat.le_refl _) (Nat.le_add_right _ _) (by omega)

def replayBook (t : Tape) : List (Input u) → DriverState → Book → Book
  | [], _, h => h
  | i::is, st, h =>
    let next := if st.count.x.out = 0 then observe t st i (answer t st i) h else h
    replayBook t is (stepRequest t st i) next

theorem replayBound (t : Tape) (xs : List (Input u)) (st : DriverState)
    (h : Book) (v : ok u st h) :
    ok u (xs.foldl (stepRequest t) st) (replayBook t xs st h) := by
  induction xs generalizing st h with
  | nil => exact v
  | cons i is ih =>
    simp only [replayBook,List.foldl_cons]
    apply ih
    unfold stepRequest
    split
    · exact observed _ _ _ _ _ v
    · exact v

def log (x : Path u) := (replayBook x.tape (selected x) {} {}).checks
theorem fits (x : Path u) : (log x).length ≤ slots .binding (sizes x) :=
  (replayBound x.tape (selected x) {} {}
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩).2.2.2
#print axioms fits
#print axioms snapshot

-- Arithmetic guards for the three target families. A zero denominator
-- contributes no entry. Indices here are zero based.
inductive Target (t : Tape) (s : Nat) (h : Book) (r : Nat) : Prop where
  | prior : r ∈ h.residues → Target t s h r
  | roster (l : Roster) (j : Nat) : l ∈ h.lists → j < s →
      ratio t (l.v (2*j+3)) (l.v (2*j+2)) = some r → Target t s h r
  | old (z : Row) (l : Roster) (j : Nat) : z ∈ h.rows → j < s →
      h.lists.find? (fun a => a.Q == z.key.2.1) = some l →
      ratio t (z.v (2*j+3) + z.c*l.v (2*j+3))
        (z.v (2*j+2) + z.c*l.v (2*j+2)) = some r → Target t s h r

theorem listed {t s h r} (a : Target t s h r) : r ∈ targets t s h := by
  simp only [targets,List.mem_append]
  cases a with
  | prior hr => exact .inl (.inl hr)
  | roster l j hl hj e =>
    exact .inl (.inr (List.mem_flatMap.mpr ⟨l,hl,
      List.mem_filterMap.mpr ⟨j,List.mem_range.mpr hj,e⟩⟩))
  | old z l j hz hj found e =>
    right
    refine List.mem_flatMap.mpr ⟨z,hz,?_⟩
    unfold oldTargets
    rw [found]
    exact List.mem_filterMap.mpr ⟨j,List.mem_range.mpr hj,e⟩

theorem keeps (t : Tape) (st : DriverState) (i : Input u) (z : Result)
    (h : Book) (x : Comparison) (hx : x ∈ h.checks) :
    x ∈ (observe t st i z h).checks := by
  have before : x ∈ (register t st i z.tag h).checks := by
    unfold register
    split <;> exact hx
  simp only [observe]
  split
  · rw [snapshot]
    exact List.mem_append.mpr (.inl before)
  · split
    · unfold remember
      split <;> exact before
    · exact before

theorem persists (t : Tape) (xs : List (Input u)) (st : DriverState)
    (h : Book) (x : Comparison) (hx : x ∈ h.checks) :
    x ∈ (replayBook t xs st h).checks := by
  induction xs generalizing st h with
  | nil => exact hx
  | cons i is ih =>
    simp only [replayBook]
    apply ih
    split
    · exact keeps _ _ _ _ _ _ hx
    · exact hx

theorem cut (t : Tape) (xs ys : List (Input u)) (st : DriverState) (h : Book) :
    replayBook t (xs ++ ys) st h =
      replayBook t ys (xs.foldl (stepRequest t) st) (replayBook t xs st h) := by
  induction xs generalizing st h with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append,replayBook,List.foldl_cons,ih]

-- Any fresh binding anywhere in a selected execution contributes every
-- matching pre-draw target to the final catalogue, even after termination.
theorem detected (x : Path u) (xs ys : List (Input u)) (i : Input u)
    (splitAt : selected x = xs ++ i :: ys) :
    let st := process x.tape xs
    let z := answer x.tape st i
    let h := register x.tape st i z.tag (replayBook x.tape xs {} {})
    let Q := aggregate x.tape st i z.tag
    let raw := x.tape.binding (i.arg.U.x,i.arg.V.x,Q,i.arg.m)
    st.count.x.out = 0 → z.nested = true →
    Target x.tape u.s h (raw % x.tape.n) →
    ∃ j, matchesAt x.tape.n (log x) j := by
  intro st z h Q raw live fresh target
  have bind : addsBind z.tag = 1 := by
    have le : z.nested.toNat ≤ addsBind z.tag :=
      (casesOK x.tape st.db st.live st.count.x.starts st.count.x.delivered i.port i.arg).2.2
    rw [fresh] at le
    cases e : z.tag <;> simp [e,addsBind,transition,Bool.toNat] at le ⊢
  have hx : (⟨raw,raw%x.tape.n,.binding (i.arg.U.x,i.arg.V.x,Q,i.arg.m)⟩ : Comparison) ∈ (observe x.tape st i z
      (replayBook x.tape xs {} {})).checks := by
    simp only [observe,fresh,bind,beq_self_eq_true,Bool.and_self,if_true,snapshot]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,listed target,rfl⟩))
  have last : (⟨raw,raw%x.tape.n,.binding (i.arg.U.x,i.arg.V.x,Q,i.arg.m)⟩ : Comparison) ∈ log x := by
    rw [log,splitAt,cut,replayBook]
    change _ ∈ (replayBook x.tape ys (stepRequest x.tape st i)
      (if st.count.x.out = 0 then observe x.tape st i z (replayBook x.tape xs {} {})
       else replayBook x.tape xs {} {})).checks
    rw [if_pos live]
    exact persists _ _ _ _ _ hx
  obtain ⟨j,hj⟩ := List.getElem?_of_mem last
  exact ⟨j,_,hj,rfl⟩
#print axioms detected
end Audit.Finite.Binding
