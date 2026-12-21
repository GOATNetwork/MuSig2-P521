import ChallengeLog
namespace Audit.Finite.RosterLog
open Audit.Concrete
variable {u : Budget}

-- Raw values are used only after selecting a pivot from the frozen slopes.
structure Column where
  vec : Vec
  log : Nat
  raw : Nat
  index : Nat
  addr : Nat × Nat

def columns (t : Tape) (ps : List Point) : List Column :=
  ps.zipIdx.map fun (p,j) =>
    ⟨if p.x == t.Y 1 then unit 1 else p.v, t.log p.x,
     if j = 1 then 1 else t.weight (t.digest (names ps)) p.x,j,(t.digest (names ps),p.x)⟩

def affine (t : Tape) (cs : List Column) (f : Column → Nat) (rhs : Nat) :
    Option Comparison := do
  let pivot ← cs.find? (fun a => a.index != 1 && f a % t.n != 0)
  let rest := cs.foldl (fun acc a =>
    if a.index = pivot.index then acc else (acc + a.raw*f a)%t.n) 0
  return ⟨pivot.raw,(Challenge.sub t.n rhs rest * t.inv (f pivot % t.n))%t.n,.weight pivot.addr.1 pivot.addr.2⟩

def memberK (cs : List Column) (i : Nat) := cs.any (fun a => a.vec i != 0)

def first (t : Tape) (cs : List Column) (j : Nat) :=
  let i := 2*j+2
  let k := if memberK cs i then i else i+1
  affine t cs (fun a => a.vec k) 0

def second (t : Tape) (cs : List Column) (b j : Nat) :=
  let i := 2*j+2
  if memberK cs i then
    affine t cs (fun a => Challenge.sub t.n (a.vec (i+1)) (b*a.vec i)) 0
  else none

-- Test 3 uses completed bindings and their owners at the prior cut.
def owner (h : Challenge.History) (w : Challenge.Prior) :=
  h.lists.find? (fun a => a.l.Q == w.key.2.1)

def product (n : Nat) (h : Challenge.History) (cs : List Column) (j : Nat) :
    Option Nat := do
  let i := 2*j+2
  if !(memberK cs i) then return 0
  let [w] := h.prior.filter (fun w => (owner h w).isSome &&
    cs.all (fun a => a.vec (i+1) == w.b*a.vec i%n)) | none
  let l ← owner h w
  return l.l.alpha*w.c%n

def third (t : Tape) (h : Challenge.History) (cs : List Column) (s : Nat) :
    Option Comparison := do
  let hs ← (List.range s).mapM (product t.n h cs)
  affine t cs (fun a => hs.zipIdx.foldl
    (fun acc (v,j) => Challenge.sub t.n acc (v*a.vec (2*j+2))) (a.vec 1)) 0

structure Book where
  hist : Challenge.History := {}
  keys : List Nat := []
  checks : List Comparison := []
  seen : Audit.Finite.History := {}

def tests (t : Tape) (cs : List Column) (h : Book) (s : Nat) :=
  ((0 :: h.keys).filterMap (fun q => affine t cs Column.log (t.log q))) ++
  (List.range s).filterMap (first t cs) ++
  h.hist.prior.flatMap (fun w => (List.range s).filterMap (second t cs w.b)) ++
  (third t h.hist cs s).toList

def width (s d b c : Nat) := d+b+c+s+s*b+1

theorem length (t : Tape) (cs : List Column) (h : Book) (s d b c : Nat)
    (key : h.keys.length ≤ d+b+c) (prior : h.hist.prior.length ≤ b) :
    (tests t cs h s).length ≤ width s (d+1) b c := by
  simp only [tests,List.length_append]
  have a := List.length_filterMap_le (fun q => affine t cs Column.log (t.log q)) (0::h.keys)
  have e := List.length_filterMap_le (first t cs) (List.range s)
  have f : (h.hist.prior.flatMap (fun w => (List.range s).filterMap
      (second t cs w.b))).length ≤ s*b := by
    rw [Nat.mul_comm]
    apply Nat.le_trans _ (Nat.mul_le_mul_right s prior)
    generalize h.hist.prior = ws
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (Nat.le_trans (List.length_filterMap_le _ _) (by simp))
  have z : (third t h.hist cs s).toList.length ≤ 1 := by cases third t h.hist cs s <;> simp
  simp only [List.length_cons,List.length_range] at a e
  unfold width
  omega

def fresh (t : Tape) (st : DriverState) (i : Input u) (z : Result) :=
  addsList z.tag == 1 && eligible t i.arg.ps && (st.db.lists (names i.arg.ps)).isNone

abbrev unseen (t : Tape) (ps : List Point) (h : Book) :=
  (h.seen.digests ++ h.seen.weights).contains (t.digest (names ps) % 2^512) = false

def observe (t : Tape) (st : DriverState) (i : Input u) (z : Result) (h : Book) : Book :=
  let ps := i.arg.ps
  let listKeys := if fresh t st i z then [(roster t st.db ps).2.1.Q] else []
  -- The nested challenge and its parent have the same key field.
  let queryKeys := if z.nested || Binding.direct z.tag == 1 then
      [Binding.aggregate t st i z.tag] else []
  let rows := if fresh t st i z ∧ unseen t ps h then tests t (columns t ps) h u.s else []
  ⟨Challenge.observe t st i z h.hist,listKeys ++ queryKeys ++ h.keys,h.checks ++ rows,record t st i z.tag h.seen⟩

def ok (u : Budget) (st : DriverState) (h : Book) :=
  let e := st.count
  Challenge.ok u st h.hist ∧ h.keys.length ≤ e.x.lists+e.x.binds+e.chals ∧
  h.checks.length ≤ e.x.lists * width u.s e.x.lists e.x.binds e.chals

theorem observed (t : Tape) (st : DriverState) (i : Input u) (z : Result)
    (h : Book) (v : ok u st h) : ok u (update st i z) (observe t st i z h) := by
  let e := (update st i z).count
  have eq : e.x.lists = st.count.x.lists + addsList z.tag ∧
      e.x.binds = st.count.x.binds + addsBind z.tag ∧
      e.chals = st.count.chals + Binding.direct z.tag + z.nested.toNat := by
    simp only [e,update,advance,event,Work.chals]
    cases z.tag <;> simp [transition,addsList,addsBind,Binding.direct] <;> omega
  have dl : st.count.x.lists ≤ e.x.lists := by omega
  have db : st.count.x.binds ≤ e.x.binds := by omega
  have dc : st.count.chals ≤ e.chals := by omega
  have add : fresh t st i z → e.x.lists = st.count.x.lists + 1 := by
    simp only [fresh,Bool.and_eq_true,beq_iff_eq]
    intro a
    rw [eq.1,a.1.1]
  have more : (z.nested || Binding.direct z.tag == 1) = true →
      st.count.chals+1 ≤ e.chals := by
    intro a
    cases hz : z.nested <;> simp [hz] at a eq <;> omega
  have hm := Nat.mul_le_mul_left u.s db
  let w := width u.s e.x.lists e.x.binds e.chals
  have old : h.checks.length ≤ st.count.x.lists*w :=
    Nat.le_trans v.2.2 (Nat.mul_le_mul_left _ (by unfold w width; omega))
  refine ⟨Challenge.observed _ _ _ _ _ v.1,?_,?_⟩
  · have k := v.2.1
    change (observe t st i z h).keys.length ≤ e.x.lists+e.x.binds+e.chals
    simp only [observe,List.length_append]
    split <;> split <;> simp only [List.length_cons,List.length_nil] <;>
      (rename_i a b; (try have := add a); (try have := more b); omega)
  · change (observe t st i z h).checks.length ≤ e.x.lists*w
    simp only [observe,List.length_append]
    split
    · rename_i a
      rw [add a.1,Nat.succ_mul]
      apply Nat.add_le_add old
      apply Nat.le_trans (length _ _ _ _ _ _ _ v.2.1 v.1.1)
      unfold w width
      rw [add a.1]
      omega
    · rw [List.length_nil,Nat.add_zero]
      exact Nat.le_trans old (Nat.mul_le_mul_right _ dl)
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
theorem fits (x : Path u) : (log x).length ≤ slots .roster (sizes x) :=
  (replayBound x.tape (selected x) {} {} ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,Nat.zero_le _,Nat.zero_le _⟩).2.2

#print axioms fits

inductive Target (t : Tape) (cs : List Column) (h : Book) (s : Nat) (z : Comparison) : Prop where
  | point (q : Nat) : q ∈ 0::h.keys → affine t cs Column.log (t.log q) = some z →
      Target t cs h s z
  | slot (j : Nat) : j < s → first t cs j = some z → Target t cs h s z
  | slope (w : Challenge.Prior) (j : Nat) : w ∈ h.hist.prior → j < s →
      second t cs w.b j = some z → Target t cs h s z
  | final : third t h.hist cs s = some z → Target t cs h s z

theorem listed {t cs h s z} (a : Target t cs h s z) : z ∈ tests t cs h s := by
  simp only [tests,List.mem_append]
  cases a with
  | point q hq e => exact .inl (.inl (.inl (List.mem_filterMap.mpr ⟨q,hq,e⟩)))
  | slot j hj e => exact .inl (.inl (.inr (List.mem_filterMap.mpr ⟨j,List.mem_range.mpr hj,e⟩)))
  | slope w j hw hj e =>
    exact .inl (.inr (List.mem_flatMap.mpr ⟨w,hw,
      List.mem_filterMap.mpr ⟨j,List.mem_range.mpr hj,e⟩⟩))
  | final e => right; rw [e]; simp
theorem persists (t : Tape) (xs : List (Input u)) (st : DriverState)
    (h : Book) (x : Comparison) (hx : x ∈ h.checks) :
    x ∈ (replayBook t xs st h).checks := by
  induction xs generalizing st h with
  | nil => exact hx
  | cons i is ih =>
    simp only [replayBook]
    apply ih
    split
    · exact List.mem_append.mpr (.inl hx)
    · exact hx

theorem cut (t : Tape) (xs ys : List (Input u)) (st : DriverState) (h : Book) :
    replayBook t (xs ++ ys) st h =
      replayBook t ys (xs.foldl (stepRequest t) st) (replayBook t xs st h) := by
  induction xs generalizing st h with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append,replayBook,List.foldl_cons,ih]


theorem detected (x : Path u) (xs ys : List (Input u)) (i : Input u)
    (splitAt : selected x = xs ++ i :: ys)
    (live : (process x.tape xs).count.x.out = 0)
    (init : fresh x.tape (process x.tape xs) i (answer x.tape (process x.tape xs) i))
    (free : unseen x.tape i.arg.ps (replayBook x.tape xs {} {}))
    (z : Comparison)
    (target : Target x.tape (columns x.tape i.arg.ps)
      (replayBook x.tape xs {} {}) u.s z) (equal : z.raw % x.tape.n = z.target) :
    ∃ j, matchesAt x.tape.n (log x) j := by
  let st := process x.tape xs
  let h := replayBook x.tape xs {} {}
  have hx : z ∈ (observe x.tape st i (answer x.tape st i) h).checks := by
    apply List.mem_append.mpr
    right
    change z ∈ (if fresh x.tape st i (answer x.tape st i) ∧ unseen x.tape i.arg.ps h then
      tests x.tape (columns x.tape i.arg.ps) h u.s else [])
    rw [if_pos (And.intro init free)]
    exact listed target
  have last : z ∈ log x := by
    rw [log,splitAt,cut,replayBook]
    change z ∈ (replayBook x.tape ys (stepRequest x.tape st i)
      (if (process x.tape xs).count.x.out = 0 then
        observe x.tape st i (answer x.tape st i) h else h)).checks
    rw [if_pos live]
    exact persists _ _ _ _ _ hx
  obtain ⟨j,hj⟩ := List.getElem?_of_mem last
  exact ⟨j,z,hj,equal⟩
#print axioms detected

-- Vary just the selected raw column after the list cut is frozen.
def replaceRaw (j value : Nat) (a : Column) : Column :=
  {a with raw := if a.index = j then value else a.raw}

theorem productsFixed (n : Nat) (h : Challenge.History) (cs : List Column)
    (j value : Nat) :
    product n h (cs.map (replaceRaw j value)) = product n h cs := by
  funext k
  simp only [product,memberK,List.any_map,List.all_map,Function.comp_def,replaceRaw]

theorem pivotFixed (t : Tape) (cs : List Column) (f : Column → Nat) (rhs value : Nat)
    (pivot : Column)
    (chosen : cs.find? (fun a => a.index != 1 && f a % t.n != 0) = some pivot)
    (hf : ∀ a, f (replaceRaw pivot.index value a) = f a) :
    affine t (cs.map (replaceRaw pivot.index value)) f rhs =
      (affine t cs f rhs).map (fun z => {z with raw := value}) := by
  have step (acc : Nat) (a : Column) :
      (if a.index = pivot.index then acc
       else (acc + (replaceRaw pivot.index value a).raw*f a)%t.n) =
      (if a.index = pivot.index then acc else (acc+a.raw*f a)%t.n) := by
    by_cases e : a.index = pivot.index <;> simp [e,replaceRaw]
  have idx (a : Column) : (replaceRaw pivot.index value a).index = a.index := rfl
  have val : (replaceRaw pivot.index value pivot).raw = value := by simp [replaceRaw]
  have addr (a : Column) : (replaceRaw pivot.index value a).addr = a.addr := rfl
  simp [affine,addr,List.find?_map,Function.comp_def,idx,hf,chosen,List.foldl_map,step,val]
#print axioms pivotFixed

theorem seenEq (t : Tape) (xs : List (Input u)) (st : DriverState) (h : Book) :
    (replayBook t xs st h).seen = collect t xs st h.seen := by
  induction xs generalizing st h with
  | nil => rfl
  | cons i xs ih =>
    simp only [replayBook,collect,ih]
    split <;> rfl

theorem digestPersists (t : Tape) (xs : List (Input u)) (st : DriverState) (h : Book)
    (z : Comparison) (hz : z ∈ h.seen.checks) :
    z ∈ (replayBook t xs st h).seen.checks := by
  induction xs generalizing st h with
  | nil => exact hz
  | cons i xs ih =>
    simp only [replayBook]
    apply ih
    split
    · simp only [observe,record]
      split
      · exact hz
      · split
        · exact List.mem_append.mpr (.inl hz)
        · exact hz
    · exact hz

theorem screened (x : Path u) (xs ys : List (Input u)) (i : Input u)
    (splitAt : selected x = xs ++ i :: ys)
    (live : (process x.tape xs).count.x.out = 0)
    (init : fresh x.tape (process x.tape xs) i (answer x.tape (process x.tape xs) i))
    (prior : ¬ unseen x.tape i.arg.ps (replayBook x.tape xs {} {})) :
    ∃ j, matchesAt (2^512) (digestLog x) j := by
  let st := process x.tape xs
  let h := replayBook x.tape xs {} {}
  let z := answer x.tape st i
  let k := names i.arg.ps
  let d := x.tape.digest k
  let a : Comparison := ⟨d,d%2^512,.digest k⟩
  have hit : d%2^512 ∈ h.seen.digests ++ h.seen.weights := by
    apply List.contains_iff_mem.mp
    exact Bool.not_eq_false _ |>.mp prior
  have f : addsList z.tag = 1 ∧ eligible x.tape i.arg.ps ∧
      (st.db.lists k).isNone := by
    simp only [fresh,Bool.and_eq_true,beq_iff_eq] at init
    exact ⟨init.1.1,init.1.2,init.2⟩
  have nw : z.tag ≠ .hashW := by
    intro e
    have one := f.1
    rw [e] at one
    contradiction
  have hx : a ∈ (observe x.tape st i z h).seen.checks := by
    change a ∈ (record x.tape st i z.tag h.seen).checks
    simp only [record,if_neg nw]
    rw [if_pos f]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hit,rfl⟩))
  have last : a ∈ (replayBook x.tape (selected x) {} {}).seen.checks := by
    rw [splitAt,cut,replayBook]
    change a ∈ (replayBook x.tape ys (stepRequest x.tape st i)
      (if st.count.x.out = 0 then observe x.tape st i z h else h)).seen.checks
    rw [if_pos live]
    exact digestPersists _ _ _ _ _ hx
  rw [seenEq] at last
  obtain ⟨j,hj⟩ := List.getElem?_of_mem last
  exact ⟨j,a,hj,rfl⟩
end Audit.Finite.RosterLog
