import BindingLog
namespace Audit.Finite.Challenge
open Audit.Concrete
variable {u : Budget}

structure Registered where
  l : Roster
  points : List Vec

structure Prior where
  key : CKey
  b : Nat
  c : Nat

structure History where
  lists : List Registered := []
  prior : List Prior := []
  checks : List Comparison := []

-- No challenge function or current answer is available to the tests.
structure Cut where
  n : Nat
  inv : Nat → Nat
  key : CKey
  nonce : Vec
  pending : Option Nat
  lists : List Registered
  prior : List Prior

def sub (n a b : Nat) := (a+n-b%n)%n

def root (p : Cut) (a b : Nat) : Option Nat :=
  if b%p.n = 0 then none else some ((sub p.n 0 a * p.inv (b%p.n))%p.n)

def known (p : Cut) (Q : Nat) := p.lists.find? (fun l => l.l.Q == Q)
def inK (l : Registered) (i : Nat) := l.points.any (fun v => v i != 0)

def qualify (p : Cut) (l : Registered) (i : Nat) (w : Prior) :=
  w.key != p.key && (known p w.key.2.1).isSome &&
    (if inK l i then l.points.all (fun v => v (i+1) == w.b*v i%p.n)
     else p.nonce (i+1) == w.b*p.nonce i%p.n)

-- A missing or ambiguous lookup disables the final test.
def term (p : Cut) (l : Registered) (j : Nat) : Option (Nat × Nat) := do
  let i := 2*j+2
  let k := inK l i
  if !k && p.nonce i == 0 then return (0,0)
  let [w] := p.prior.filter (qualify p l i) | none
  let owner ← known p w.key.2.1
  let a := owner.l.alpha*w.c
  return (a*p.nonce i, if k then a*l.l.v i else 0)

def coefficients (p : Cut) (l : Registered) (s : Nat) :=
  (List.range s).foldlM (fun acc j => do
    let pair ← term p l j
    return (sub p.n acc.1 pair.1, sub p.n acc.2 pair.2))
    (p.nonce 1,l.l.v 1)

def finalRoot (p : Cut) (l : Registered) (s : Nat) :=
  (coefficients p l s).bind (fun pair => root p pair.1 pair.2)

def zeroTest (p : Cut) (l : Registered) (j : Nat) :=
  let i := 2*j+2
  if inK l i then root p (p.nonce i) (l.l.v i) else none

def slopeTest (p : Cut) (l : Registered) (b j : Nat) :=
  let i := 2*j+2
  root p (sub p.n (p.nonce (i+1)) (b*p.nonce i))
    (sub p.n (l.l.v (i+1)) (b*l.l.v i))

def residues (p : Cut) := p.pending.toList ++ p.prior.map Prior.b

def tests (p : Cut) (l : Registered) (s : Nat) :=
  (List.range s).filterMap (zeroTest p l) ++
  (residues p).flatMap (fun b => (List.range s).filterMap (slopeTest p l b)) ++
  (finalRoot p l s).toList

def targets (p : Cut) (s : Nat) :=
  match known p p.key.2.1 with
  | none => []
  | some l => tests p l s

theorem length (p : Cut) (s : Nat) :
    (targets p s).length ≤ s+s*(residues p).length+1 := by
  unfold targets
  split
  · exact Nat.zero_le _
  · rename_i l _
    simp only [tests,List.length_append]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
    · rw [Nat.mul_comm]
      exact Binding.flatBound _ _ _ (fun _ => Nat.le_trans (List.length_filterMap_le _ _) (by simp))
    · cases finalRoot p l s <;> simp

theorem pendingExcluded (p : Cut) (l : Registered) (s b : Nat) :
    coefficients {p with pending := some b} l s =
    coefficients {p with pending := none} l s := rfl

def register (t : Tape) (st : DriverState) (i : Input u) (tag : Tag) (h : History) :=
  let ps := i.arg.ps
  if addsList tag = 1 ∧ eligible t ps ∧ (st.db.lists (names ps)).isNone then
    let vs := ps.map (fun P => if P.x == t.Y 1 then unit 1 else P.v)
    {h with lists := ⟨(roster t st.db ps).2.1,vs⟩ :: h.lists}
  else h

def prepare (t : Tape) (st : DriverState) (i : Input u) (z : Result) (h : History) : Cut :=
  let q := i.arg
  let Q := Binding.aggregate t st i z.tag
  let g := register t st i z.tag h
  if z.nested && addsBind z.tag == 1 then
    let b := t.binding (q.U.x,q.V.x,Q,q.m)%t.n
    let R := t.add q.U.x (t.mul b q.V.x)
    let v := fun j => (q.U.v j + b*q.V.v j)%t.n
    ⟨t.n,t.inv,(R,Q,q.m),v,some b,g.lists,h.prior⟩
  else ⟨t.n,t.inv,(q.U.x,Q,q.m),q.U.v,none,g.lists,h.prior⟩

def active (st : DriverState) (z : Result) (p : Cut) :=
  (z.nested || Binding.direct z.tag == 1) && (st.db.first p.key).isNone

def observe (t : Tape) (st : DriverState) (i : Input u) (z : Result) (h : History) : History :=
  let p := prepare t st i z h
  let raw := t.challenge p.key
  let rows := if active st z p then (targets p u.s).map (fun r => Comparison.mk raw r (.challenge p.key)) else []
  let completed := p.pending.toList.map (fun b => Prior.mk p.key b raw)
  ⟨p.lists,completed ++ h.prior,h.checks ++ rows⟩

theorem cutFixed (t : Tape) (st : DriverState) (i : Input u) (z : Result) (h : History)
    (f : CKey → Nat) :
    prepare {t with challenge := f} st i z h = prepare t st i z h := rfl

def ok (u : Budget) (st : DriverState) (h : History) :=
  h.prior.length ≤ st.count.x.binds ∧
  h.checks.length ≤ st.count.chals * (u.s+u.s*st.count.x.binds+1)

theorem observed (t : Tape) (st : DriverState) (i : Input u) (z : Result)
    (h : History) (v : ok u st h) : ok u (update st i z) (observe t st i z h) := by
  let p := prepare t st i z h
  let n := (update st i z).count.x.binds
  let c := (update st i z).count.chals
  have eq : n = st.count.x.binds + addsBind z.tag ∧
      c = st.count.chals + Binding.direct z.tag + z.nested.toNat := by
    simp only [n,c,update,advance,event,Work.chals]
    cases z.tag <;> simp [transition,addsBind,Binding.direct] <;> omega
  have small : p.pending.toList.length + h.prior.length ≤ n := by
    have hv := v.1
    rw [eq.1]
    unfold p prepare
    dsimp only
    split
    · rename_i e
      simp only [Bool.and_eq_true,beq_iff_eq] at e
      rw [e.2]
      simp; omega
    · simpa using Nat.le_trans hv (Nat.le_add_right _ (addsBind z.tag))
  have prior : p.prior = h.prior := by unfold p prepare; dsimp only; split <;> rfl
  have nr : (residues p).length ≤ n := by simpa [residues,prior] using small
  have m := Nat.mul_le_mul_left u.s (show st.count.x.binds ≤ n by omega)
  have old : h.checks.length ≤ st.count.chals * (u.s+u.s*n+1) :=
    Nat.le_trans v.2 (Nat.mul_le_mul_left _ (by omega))
  simp only [ok,observe,List.length_append,List.length_map]
  refine ⟨small,?_⟩
  split
  · rename_i he
    have more : st.count.chals+1 ≤ c := by
      have a := (Bool.and_eq_true _ _).mp he |>.1
      cases e : z.nested <;> simp [e] at a eq <;> omega
    rw [List.length_map]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ more)
    rw [Nat.succ_mul]
    exact Nat.add_le_add old (Nat.le_trans (length p _) (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ nr) _) _))
  · rw [List.length_nil,Nat.add_zero]
    exact Nat.le_trans old (Nat.mul_le_mul_right _ (show st.count.chals ≤ c by omega))

def replayHistory (t : Tape) : List (Input u) → DriverState → History → History
  | [], _, h => h
  | i::is, st, h =>
    let next := if st.count.x.out = 0 then observe t st i (answer t st i) h else h
    replayHistory t is (stepRequest t st i) next

theorem replayBound (t : Tape) (xs : List (Input u)) (st : DriverState)
    (h : History) (v : ok u st h) :
    ok u (xs.foldl (stepRequest t) st) (replayHistory t xs st h) := by
  induction xs generalizing st h with
  | nil => exact v
  | cons i is ih =>
    simp only [replayHistory,List.foldl_cons]
    apply ih
    unfold stepRequest
    split
    · exact observed _ _ _ _ _ v
    · exact v

def log (x : Path u) := (replayHistory x.tape (selected x) {} {}).checks
theorem fits (x : Path u) : (log x).length ≤ slots .challenge (sizes x) :=
  (replayBound x.tape (selected x) {} {} ⟨Nat.zero_le _,Nat.zero_le _⟩).2

def schedule (t : Tape) (st : DriverState) (i : Input u) (h : History) :=
  let z := answer t st i
  let p := prepare t st i z h
  (p,active st z p)

theorem bindFixed (t : Tape) (f : CKey → Nat) (s U V Q m) :
    (binding {t with challenge := f} s U V Q m).2.1.R = (binding t s U V Q m).2.1.R ∧
    (binding {t with challenge := f} s U V Q m).2.2 = (binding t s U V Q m).2.2 := by
  cases e : s.bindings (U.x,V.x,Q,m) <;> simp only [binding,e] <;> simp

theorem rosterFixed (t : Tape) (f : CKey → Nat) (s ps) :
    roster {t with challenge := f} s ps = roster t s ps := rfl

theorem eligibleFixed (t : Tape) (f : CKey → Nat) (ps) :
    eligible {t with challenge := f} ps = eligible t ps := rfl

def shape (z : Result) : Result := ⟨z.tag,{},.error,0,z.nested⟩

theorem simple (t : Tape) (st : DriverState) (i : Input u) (z : Result) (h : History) :
    (prepare t st i z h,active st z (prepare t st i z h)) =
    (prepare t st i (shape z) h,active st (shape z) (prepare t st i (shape z) h)) := rfl

set_option maxHeartbeats 2000000 in
theorem scheduleFixed (t : Tape) (st : DriverState) (i : Input u) (h : History)
    (f : CKey → Nat) :
    schedule {t with challenge := f} st i h = schedule t st i h := by
  simp only [schedule,cutFixed]
  rw [simple, simple t st i (answer t st i)]
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only [rosterFixed,eligibleFixed, (bindFixed t f _ _ _ _ _).1,
    (bindFixed t f _ _ _ _ _).2,shape]
  all_goals repeat' first | rfl | split

#print axioms scheduleFixed
#print axioms fits

inductive Target (p : Cut) (s r : Nat) : Prop where
  | zero (l : Registered) (j : Nat) : known p p.key.2.1 = some l →
      j < s → zeroTest p l j = some r → Target p s r
  | slope (l : Registered) (b j : Nat) : known p p.key.2.1 = some l →
      b ∈ residues p → j < s → slopeTest p l b j = some r → Target p s r
  | final (l : Registered) : known p p.key.2.1 = some l →
      finalRoot p l s = some r → Target p s r

theorem listed {p s r} (a : Target p s r) : r ∈ targets p s := by
  cases a with
  | zero l j k hj e =>
    simp only [targets,k,tests,List.mem_append]
    exact .inl (.inl (List.mem_filterMap.mpr ⟨j,List.mem_range.mpr hj,e⟩))
  | slope l b j k hb hj e =>
    simp only [targets,k,tests,List.mem_append]
    exact .inl (.inr (List.mem_flatMap.mpr ⟨b,hb,
      List.mem_filterMap.mpr ⟨j,List.mem_range.mpr hj,e⟩⟩))
  | final l k e => simp [targets,k,tests,e]

theorem persists (t : Tape) (xs : List (Input u)) (st : DriverState)
    (h : History) (x : Comparison) (hx : x ∈ h.checks) :
    x ∈ (replayHistory t xs st h).checks := by
  induction xs generalizing st h with
  | nil => exact hx
  | cons i is ih =>
    simp only [replayHistory]
    apply ih
    split
    · exact List.mem_append.mpr (.inl hx)
    · exact hx

theorem cut (t : Tape) (xs ys : List (Input u)) (st : DriverState) (h : History) :
    replayHistory t (xs ++ ys) st h =
      replayHistory t ys (xs.foldl (stepRequest t) st) (replayHistory t xs st h) := by
  induction xs generalizing st h with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append,replayHistory,List.foldl_cons,ih]

def before (x : Path u) (xs : List (Input u)) (i : Input u) :=
  schedule x.tape (process x.tape xs) i (replayHistory x.tape xs {} {})

theorem detected (x : Path u) (xs ys : List (Input u)) (i : Input u)
    (splitAt : selected x = xs ++ i :: ys)
    (live : (process x.tape xs).count.x.out = 0)
    (fresh : (before x xs i).2 = true)
    (hit : Target (before x xs i).1 u.s (x.tape.challenge (before x xs i).1.key % 2^256)) :
    ∃ j, matchesAt (2^256) (log x) j := by
  let st := process x.tape xs
  let h := replayHistory x.tape xs {} {}
  let z := answer x.tape st i
  let p := prepare x.tape st i z h
  let raw := x.tape.challenge p.key
  change active st z p = true at fresh
  have hx : (⟨raw,raw%2^256,.challenge p.key⟩ : Comparison) ∈ (observe x.tape st i z h).checks := by
    apply List.mem_append.mpr
    right
    change _ ∈ (if active st z p then (targets p u.s).map (fun r => Comparison.mk raw r (.challenge p.key)) else [])
    rw [if_pos fresh]
    exact List.mem_map.mpr ⟨_,listed hit,rfl⟩
  have last : (⟨raw,raw%2^256,.challenge p.key⟩ : Comparison) ∈ log x := by
    rw [log,splitAt,cut,replayHistory]
    change _ ∈ (replayHistory x.tape ys (stepRequest x.tape st i)
      (if (process x.tape xs).count.x.out = 0 then observe x.tape st i z h else h)).checks
    rw [if_pos live]
    exact persists _ _ _ _ _ hx
  obtain ⟨j,hj⟩ := List.getElem?_of_mem last
  exact ⟨j,_,hj,rfl⟩

#print axioms detected

private theorem rangeHits (m : Nat) (rs : List Nat) :
    mass (List.range m) (fun c => c ∈ rs) ≤ rs.length := by
  induction rs with
  | nil => simp [mass]
  | cons r rs ih =>
    have one := single (List.range m) id (by simp [List.nodup_range]) r
    exact Nat.le_trans (cover _ _ (fun c => c ∈ rs) (fun c => id c = r)
      (by intro c _ h; exact (List.mem_cons.mp h).symm)) (Nat.add_le_add ih one)

-- Count all possible answers at one fixed pre-draw state. The actual
-- dispatcher runs for each candidate answer, including on output.
def flags (t : Tape) (st : DriverState) (i : Input u) (h : History) :=
  let q := schedule t st i h
  q.2 = true ∧ Target q.1 u.s (t.challenge q.1.key % 2^256)

theorem fixedDraw (t : Tape) (st : DriverState) (i : Input u) (h : History) :
    let p := (schedule t st i h).1
    mass (List.range (2^256)) (fun c =>
      flags {t with challenge := put t.challenge p.key c} st i h)
    ≤ u.s+u.s*(residues p).length+1 := by
  intro p
  have cap := Nat.le_trans (rangeHits (2^256) (targets p u.s)) (length p u.s)
  have e := cover (List.range (2^256))
    (fun c => flags {t with challenge := put t.challenge p.key c} st i h)
    (fun c => c ∈ targets p u.s) (fun _ => False) (by
      intro c hc bad
      left
      simp only [flags,scheduleFixed,put,p,if_true,Nat.mod_eq_of_lt (List.mem_range.mp hc)] at bad
      exact listed bad.2)
  have z : mass (List.range (2^256)) (fun _ => False) = 0 := by simp [mass]
  rw [z,Nat.add_zero] at e
  exact Nat.le_trans e cap
#print axioms fixedDraw
end Audit.Finite.Challenge
