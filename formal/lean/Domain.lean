import Instance
set_option exponentiation.threshold 600
namespace Audit.Finite.Domain
open Audit.Concrete Adaptive
variable {u : Budget}

-- Addresses whose fields are below B, with messages of length at most M
-- and key lists of length at most N.
def SmallMsg (B M : Nat) (m : List Nat) := m.length ≤ M ∧ ∀ x ∈ m, x < B

def Small (B M N : Nat) : Address → Prop
  | .digest k => SmallMsg B N k
  | .weight d p => d < B ∧ p < B
  | .binding (a,b,Q,m) => a < B ∧ b < B ∧ Q < B ∧ SmallMsg B M m
  | .challenge (R,Q,m) => R < B ∧ Q < B ∧ SmallMsg B M m
  | .reserve _ => False

structure SmallInput (B M : Nat) (i : Input u) : Prop where
  ps : ∀ p ∈ i.arg.ps, p.x < B
  U : i.arg.U.x < B
  V : i.arg.V.x < B
  Q : i.arg.Q < B
  m : SmallMsg B M i.arg.m

structure SmallTape (B : Nat) (t : Tape) : Prop where
  add : ∀ P Q, t.add P Q < B
  digest : ∀ k, t.digest k < B
  pos : 0 < B

def SmallLedger (B : Nat) (s : Ledger) := ∀ k l, s.lists k = some l → l.Q < B

variable {B M : Nat} {t : Tape}

theorem foldQ {X : Type} (f : Roster → X → Roster) (step : ∀ a x, (f a x).Q < B)
    (xs : List X) (a : Roster) (ha : a.Q < B) : (xs.foldl f a).Q < B := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih _ (step _ _)

theorem rosterSmall (tp : SmallTape B t) (s : Ledger) (ok : SmallLedger B s) (ps : List Point) :
    SmallLedger B (roster t s ps).1 ∧ (roster t s ps).2.1.Q < B := by
  cases e : s.lists (names ps) with
  | some l =>
    simp only [roster,e]
    exact ⟨ok,ok _ _ e⟩
  | none =>
    simp only [roster,e]
    have q : ∀ c : Bool, (if c then
        ps.zipIdx.foldl (fun (a : Roster) (x : Point × Nat) =>
          match x with
          | (P,i) =>
          (⟨t.add a.Q (t.mul (if i = 1 then 1 else t.weight (t.digest (names ps)) P.x % t.n) P.x),
            fun j => (a.v j + (if i = 1 then 1 else t.weight (t.digest (names ps)) P.x % t.n)*
              (if (P.x == t.Y 1) = true then unit 1 else P.v) j)%t.n,
            if (P.x == t.Y 1) = true then
              (if i = 1 then 1 else t.weight (t.digest (names ps)) P.x % t.n) else a.alpha⟩ : Roster))
          ⟨0,fun _ => 0,0⟩
        else (⟨0,fun _ => 0,0⟩ : Roster)).Q < B := by
      intro c
      split
      · exact foldQ _ (fun _ _ => tp.add _ _) _ _ tp.pos
      · exact tp.pos
    refine ⟨?_,q _⟩
    intro k l hl
    simp only [put] at hl
    split at hl
    · cases hl; exact q _
    · exact ok k l hl

theorem challengeLists (s : Ledger) (R : Point) (Q : Nat) (m : Msg) :
    (challenge t s R Q m).1.lists = s.lists := by
  cases e : s.first (R.x,Q,m) <;> simp [challenge,e]

theorem bindingLists (s : Ledger) (U V : Point) (Q : Nat) (m : Msg) :
    (binding t s U V Q m).1.lists = s.lists := by
  cases e : s.bindings (U.x,V.x,Q,m) <;> simp [binding,e,challengeLists]

theorem dispatchSmall (tp : SmallTape B t) (share : Nat → Nat → Nat → Nat) (s : Ledger)
    (ok : SmallLedger B s) (live : List Nat) (a r : Nat) (port : Port) (q : Packet u) :
    SmallLedger B (dispatchWith share t s live a r port q).ledger := by
  have ro := (rosterSmall tp s ok q.ps).1
  have bi : ∀ (s' : Ledger) U V Q m, SmallLedger B s' → SmallLedger B (binding t s' U V Q m).1 :=
    fun s' U V Q m h k l e => h k l (by rw [bindingLists] at e; exact e)
  have ch : ∀ (s' : Ledger) R Q m, SmallLedger B s' → SmallLedger B (challenge t s' R Q m).1 :=
    fun s' R Q m h k l e => h k l (by rw [challengeLists] at e; exact e)
  cases port <;> simp only [dispatchWith]
  · exact ok
  · repeat' split
    · exact ok
    · exact ro
    · exact bi _ _ _ _ _ ro
    · exact bi _ _ _ _ _ ro
  · exact ro
  · exact ok
  · exact bi _ _ _ _ _ ok
  · exact ch _ _ _ _ ok
  · repeat' split
    · exact ro
    · exact ch _ _ _ _ ro
    · exact ch _ _ _ _ ro

theorem stepSmall (tp : SmallTape B t) (st : DriverState) (i : Input u)
    (ok : SmallLedger B st.db) : SmallLedger B (stepRequest t st i).db := by
  unfold stepRequest
  split
  · exact dispatchSmall tp _ _ ok _ _ _ _ _
  · exact ok

def All (B M N : Nat) (xs : List Comparison) := ∀ z ∈ xs, Small B M N z.address

theorem All.append {N : Nat} {xs ys : List Comparison} (a : All B M N xs) (b : All B M N ys) :
    All B M N (xs ++ ys) := fun z hz => (List.mem_append.mp hz).elim (a z) (b z)

theorem namesSmall (i : Input u) (sm : SmallInput B M i) : SmallMsg B u.N (names i.arg.ps) := by
  refine ⟨by simpa [names] using i.arg.size,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact sm.ps p hp

theorem digestSmall (t : Tape) (is : List (Input u)) (st : DriverState) (h : Audit.Finite.History)
    (small : ∀ i ∈ is, SmallInput B M i) (ok : All B M u.N h.checks) :
    All B M u.N (collect t is st h).checks := by
  induction is generalizing st h with
  | nil => exact ok
  | cons i is ih =>
    simp only [collect]
    apply ih _ _ (fun j hj => small j (List.mem_cons_of_mem _ hj))
    split
    · simp only [record]
      split
      · exact ok
      · split
        · apply ok.append
          intro z hz
          obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
          exact namesSmall i (small i (List.mem_cons_self ..))
        · exact ok
    · exact ok

theorem aggregateSmall (tp : SmallTape B t) (st : DriverState) (i : Input u) (tag : Tag)
    (sm : SmallInput B M i) (ok : SmallLedger B st.db) : Binding.aggregate t st i tag < B := by
  unfold Binding.aggregate
  split
  · exact sm.Q
  · exact (rosterSmall tp _ ok _).2

theorem bindingSmall (tp : SmallTape B t) (is : List (Input u)) (st : DriverState) (h : Binding.Book)
    (small : ∀ i ∈ is, SmallInput B M i) (led : SmallLedger B st.db)
    (ok : All B M u.N h.checks) :
    All B M u.N (Binding.replayBook t is st h).checks := by
  induction is generalizing st h with
  | nil => exact ok
  | cons i is ih =>
    simp only [Binding.replayBook]
    have si := small i (List.mem_cons_self ..)
    apply ih _ _ (fun j hj => small j (List.mem_cons_of_mem _ hj)) (stepSmall tp st i led)
    split
    · have reg : All B M u.N (Binding.register t st i (answer t st i).tag h).checks := by
        unfold Binding.register; split <;> exact ok
      simp only [Binding.observe]
      split
      · rw [Binding.snapshot]
        apply reg.append
        intro z hz
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
        exact ⟨si.U,si.V,aggregateSmall tp st i _ si led,si.m⟩
      · split
        · unfold Binding.remember; split <;> exact reg
        · exact reg
    · exact ok

theorem challengeSmall (tp : SmallTape B t) (is : List (Input u)) (st : DriverState)
    (h : Challenge.History) (small : ∀ i ∈ is, SmallInput B M i) (led : SmallLedger B st.db)
    (ok : All B M u.N h.checks) :
    All B M u.N (Challenge.replayHistory t is st h).checks := by
  induction is generalizing st h with
  | nil => exact ok
  | cons i is ih =>
    simp only [Challenge.replayHistory]
    have si := small i (List.mem_cons_self ..)
    apply ih _ _ (fun j hj => small j (List.mem_cons_of_mem _ hj)) (stepSmall tp st i led)
    split
    · simp only [Challenge.observe]
      apply ok.append
      split
      · intro z hz
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
        have q := aggregateSmall tp st i (answer t st i).tag si led
        simp only [Challenge.prepare]
        split
        · exact ⟨tp.add _ _,q,si.m⟩
        · exact ⟨si.U,q,si.m⟩
      · intro z hz; cases hz
    · exact ok

open RosterLog in
theorem pivotSmall (tp : SmallTape B t) (ps : List Point) (psm : ∀ p ∈ ps, p.x < B)
    (f : Column → Nat) (rhs : Nat) (z : Comparison)
    (hz : affine t (columns t ps) f rhs = some z) : Small B M u.N z.address := by
  unfold affine at hz
  cases e : (columns t ps).find? (fun a => a.index != 1 && f a % t.n != 0) with
  | none => simp [e] at hz
  | some a =>
    simp [e] at hz
    subst z
    obtain ⟨⟨p,j⟩,hp,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    exact ⟨tp.digest _,psm p (List.fst_mem_of_mem_zipIdx hp)⟩

open RosterLog in
theorem batchSmall (tp : SmallTape B t) (ps : List Point) (psm : ∀ p ∈ ps, p.x < B)
    (h : Book) (s : Nat) : All B M u.N (tests t (columns t ps) h s) := by
  intro z hz
  simp only [tests,List.mem_append,List.mem_filterMap,List.mem_flatMap] at hz
  rcases hz with ((⟨q,_,e⟩ | ⟨j,_,e⟩) | ⟨w,_,j,_,e⟩) | hz
  · exact pivotSmall tp ps psm _ _ _ e
  · exact pivotSmall tp ps psm _ _ _ e
  · simp only [second] at e
    split at e
    · exact pivotSmall tp ps psm _ _ _ e
    · contradiction
  · have e := Option.mem_toList.mp hz
    unfold third at e
    cases a : (List.range s).mapM (product t.n h.hist (columns t ps)) with
    | none => simp [a] at e
    | some hs =>
      simp [a] at e
      exact pivotSmall tp ps psm _ _ _ e

open RosterLog in
theorem rosterSmallLog (tp : SmallTape B t) (is : List (Input u)) (st : DriverState) (h : Book)
    (small : ∀ i ∈ is, SmallInput B M i) (ok : All B M u.N h.checks) :
    All B M u.N (replayBook t is st h).checks := by
  induction is generalizing st h with
  | nil => exact ok
  | cons i is ih =>
    simp only [replayBook]
    apply ih _ _ (fun j hj => small j (List.mem_cons_of_mem _ hj))
    split
    · simp only [observe]
      apply ok.append
      split
      · exact batchSmall tp _ (small i (List.mem_cons_self ..)).ps _ _
      · intro z hz; cases hz
    · exact ok

-- All four logs of a path charge small addresses only.
theorem rowsSmall (x : Path u) (tp : SmallTape B x.tape)
    (small : ∀ i ∈ selected x, SmallInput B M i) (k : Kind) :
    All B M u.N (Provenance.rows k x) := by
  have none : All B M u.N [] := fun z hz => by cases hz
  have led : SmallLedger B ({} : DriverState).db := fun k l e => by cases e
  cases k
  · exact digestSmall _ _ _ _ small none
  · exact rosterSmallLog tp _ _ _ small none
  · exact bindingSmall tp _ _ _ small led none
  · exact challengeSmall tp _ _ _ small led none

theorem playAsked (t : Tape) (share : Nat → Nat → Nat → Nat) (ask : Policy u) (fuel : Nat)
    (st : DriverState) : ∀ i ∈ (play t share ask fuel st).1, ∃ y h, ask y h = some i := by
  induction fuel generalizing st with
  | zero => intro i hi; cases hi
  | succ fuel ih =>
    intro i hi
    simp only [play] at hi
    split at hi
    · split at hi
      · cases hi
      · rename_i j e
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨_,_,e⟩
        · exact ih _ i hi
    · cases hi

theorem memVectors (xs : List Nat) (l : List Nat) (h : ∀ x ∈ l, x ∈ xs) :
    l ∈ vectors xs l.length := by
  induction l with
  | nil => simp [vectors]
  | cons a l ih =>
    exact List.mem_flatMap.mpr ⟨a,h a (List.mem_cons_self ..),
      List.mem_map.mpr ⟨l,ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),rfl⟩⟩

def words (B L : Nat) := (List.range (L+1)).flatMap (fun n => vectors (List.range B) n)

theorem memWords {L : Nat} {m : List Nat} (h : SmallMsg B L m) : m ∈ words B L :=
  List.mem_flatMap.mpr ⟨m.length,List.mem_range.mpr (Nat.lt_succ_of_le h.1),
    memVectors _ _ (fun x hx => List.mem_range.mpr (h.2 x hx))⟩

-- Every small address, as a list.
def smallKeys (B M N : Nat) : List Address :=
  (words B N).map .digest ++
  (List.range B).flatMap (fun d => (List.range B).map (.weight d)) ++
  (List.range B).flatMap (fun a => (List.range B).flatMap (fun b => (List.range B).flatMap
    (fun Q => (words B M).map (fun m => .binding (a,b,Q,m))))) ++
  (List.range B).flatMap (fun R => (List.range B).flatMap
    (fun Q => (words B M).map (fun m => .challenge (R,Q,m))))

theorem memSmall {N : Nat} (a : Address) (h : Small B M N a) : a ∈ smallKeys B M N := by
  unfold smallKeys
  cases a with
  | digest k => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k,memWords h,rfl⟩)))
  | weight d p =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨d,List.mem_range.mpr h.1,
        List.mem_map.mpr ⟨p,List.mem_range.mpr h.2,rfl⟩⟩)))
  | binding k =>
    obtain ⟨a,b,Q,m⟩ := k
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨a,List.mem_range.mpr h.1,
        List.mem_flatMap.mpr ⟨b,List.mem_range.mpr h.2.1,
          List.mem_flatMap.mpr ⟨Q,List.mem_range.mpr h.2.2.1,
            List.mem_map.mpr ⟨m,memWords h.2.2.2,rfl⟩⟩⟩⟩))
  | challenge k =>
    obtain ⟨R,Q,m⟩ := k
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨R,List.mem_range.mpr h.1,
        List.mem_flatMap.mpr ⟨Q,List.mem_range.mpr h.2.1,
          List.mem_map.mpr ⟨m,memWords h.2.2,rfl⟩⟩⟩)
  | reserve m => exact False.elim h

theorem tableBound (width : Address → Nat) (ks : List Address) (f : Table Address)
    (hf : f ∈ tables width ks) (a : Address) : f a < width a ∨ f a = 0 := by
  induction ks generalizing f with
  | nil =>
    simp only [tables,List.mem_singleton] at hf
    subst hf; exact .inr rfl
  | cons k ks ih =>
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    simp only [put]
    split
    · rename_i e; subst e; exact .inl (List.mem_range.mp hv)
    · exact ih g hg

open Instance in
theorem tapeSmall (g : Group) (keys : List Address) (w : World) (big : 2^512 ≤ B)
    (add : ∀ P Q, g.add P Q < B) (hw : w.2 ∈ tables alphabet (domain keys)) :
    SmallTape B (tape g w) where
  add := add
  digest := by
    intro k
    have pos : 0 < B := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) big
    rcases tableBound _ _ _ hw (.digest k) with h | h
    · exact Nat.lt_of_lt_of_le h big
    · show w.2 (.digest k) < B
      rw [h]; exact pos
  pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) big
end Audit.Finite.Domain

namespace Audit.Finite.Instance
open Audit.Concrete Audit.Exact Adaptive Domain
open scoped Classical
noncomputable section
variable (g : Group) (u : Budget) {A : Type} (pol : A → Policy u) (fuel time : A → Nat)
  (output : ∀ a, 1 ≤ time a)

-- Every request the policy can make has fields below B and a message of
-- length at most M.
def Bounded (B M : Nat) (a : A) := ∀ y h i, pol a y h = some i → SmallInput B M i

-- The declared domain follows from the bound on request fields and on
-- the encoding of group sums.
theorem coveredOf (B M : Nat) (big : 2^512 ≤ B) (add : ∀ P Q, g.add P Q < B)
    (a : A) (bd : Bounded u pol B M a) :
    Covered g u pol fuel time (smallKeys B M u.N) a := by
  intro w hw k z hz
  apply memSmall
  refine rowsSmall _ (tapeSmall g _ w big add hw.2) ?_ k z hz
  intro i hi
  have mem : i ∈ (run g u pol fuel time a w).input := by
    unfold selected at hi
    split at hi
    · cases hi
    · exact hi
  obtain ⟨y,h,e⟩ := playAsked _ _ _ _ _ i mem
  exact bd y h i e

-- Distinct key names in every request the policy can make.
def Distinct (a : A) := ∀ y h i, pol a y h = some i → (names i.arg.ps).Nodup

theorem distinctNamesOf (a : A) (ds : Distinct u pol a) : DistinctNames g u pol fuel time a := by
  intro y _ t xs ys i x part _ _
  have hi : i ∈ selected x := by rw [part]; simp
  have mem : i ∈ x.input := by
    unfold selected at hi
    split at hi
    · cases hi
    · exact hi
  obtain ⟨y',h,e⟩ := playAsked _ _ _ _ _ i mem
  exact ds y' h i e

-- The reduction inequality with the oracle domain derived from the bound.
theorem boundedSecurity (B M : Nat) (big : 2^512 ≤ B) (add : ∀ P Q, g.add P Q < B)
    (within : ∀ a w, accepted ((source g u pol fuel time output (smallKeys B M u.N)).trial a w).path)
    (a : A) (bd : Bounded u pol B M a)
    (ds : Distinct u pol a)
    (adm : ∀ w, Sampled g u (smallKeys B M u.N) w →
      Rows.Sessions.Admissible (run g u pol fuel time a w)) :
    let G := (source g u pol fuel time output (smallKeys B M u.N)).game
      (law g u pol fuel time output (smallKeys B M u.N) within)
    G.family.shift (G.family.probability (G.family.realWin a)) ≤
      G.family.probability (fun w => recovered (G.run a w)) :=
  security g u pol fuel time output _ within a
    (coveredOf g u pol fuel time B M big add a bd)
    (distinctNamesOf g u pol fuel time a ds) adm

#print axioms boundedSecurity

-- Corollary 1 with the oracle domain derived from the bound.
theorem boundedCorollary (T B M : Nat) (big : 2^512 ≤ B) (add : ∀ P Q, g.add P Q < B)
    (within : ∀ a w, accepted ((source g u pol fuel time output (smallKeys B M u.N)).trial a w).path)
    (bd : ∀ a, Bounded u pol B M a)
    (ds : ∀ a, Distinct u pol a)
    (adm : ∀ a w, Sampled g u (smallKeys B M u.N) w →
      Rows.Sessions.Admissible (run g u pol fuel time a w)) :
    let G := (source g u pol fuel time output (smallKeys B M u.N)).game
      (law g u pol fuel time output (smallKeys B M u.N) within)
    (∀ a n, n < T → (∀ w, budgetedCost (G.run a w) ≤ n) →
      ¬ G.family.shift G.family.half ≤ G.family.probability (fun w => success (G.run a w))) →
    let game := familyGame G.family
    let U := max 1 (T - overhead G.budget)
    AtThreshold game U ∧
    (∀ k, 2^k + overhead G.budget ≤ T → AtThreshold game (2^k)) ∧
    ((¬ ∃ n, Qualifies game n) ∨
    ∃ t, Qualifies game t ∧ AtThreshold game t ∧ U ≤ t ∧ U.log2 ≤ t.log2) :=
  corollary g u pol fuel time output _ T within
    (fun a => coveredOf g u pol fuel time B M big add a (bd a))
    (fun a => distinctNamesOf g u pol fuel time a (ds a)) adm

#print axioms boundedCorollary

def query : Input u := ⟨.chal,{size := Nat.zero_le _, U := ⟨g.G,unit 0⟩},0⟩
def probe : A → Policy u := fun _ _ h => if h = [] then some (query g u) else none

theorem probeInput (a : A) (w : World) :
    (run g u (probe g u) fuel time a w).input = [] ∨
    (run g u (probe g u) fuel time a w).input = [query g u] := by
  simp only [run,Selection.execute]
  cases fuel a with
  | zero => left; rfl
  | succ n =>
    right
    cases n with
    | zero => simp [play,probe]; rfl
    | succ n => simp [play,probe,respond,update]; rfl

theorem probeFits (t : Tape) (hc : 1 ≤ u.c) (hL : 2*u.p+5 ≤ u.L) :
    u.Fits (process t [query g u]).count.x := by
  simp [process,stepRequest,update,answer,dispatch,dispatchWith,advance,event,query,
    Budget.Fits,transition,framed,overheadWords,zero]
  omega

theorem probeSelected (a : A) (w : World) :
    selected (run g u (probe g u) fuel time a w) = [] ∨
    selected (run g u (probe g u) fuel time a w) = [query g u] := by
  unfold selected
  split
  · exact .inl rfl
  · exact probeInput g u fuel time a w

theorem dotUnit (t : Tape) (d : Nat) : Rows.dot t (unit 0) d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [Rows.dot,ih,unit]

theorem probeAdmissible (a : A) (w : World) :
    Rows.Sessions.Admissible (run g u (probe g u) fuel time a w) := by
  intro xs ys i part live
  rcases probeSelected g u fuel time a w with e | e
  · rw [e] at part; exact absurd part (by simp)
  · rw [e] at part
    cases xs with
    | cons x xs => cases xs <;> simp at part
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at part
      obtain ⟨rfl,_⟩ := part
      refine ⟨⟨fun _ => ?_,fun h => ?_,fun h => ?_⟩,?_,?_,?_⟩
      · show ((unit 0) 0 + Rows.dot _ (unit 0) u.d) % g.n = g.log g.G
        rw [dotUnit,g.gen]
        simp [unit,Nat.mod_eq_of_lt g.one]
      · simp [query] at h
      · simp [query] at h
      · intro c hc _
        simp [query,unit,Nat.ne_of_gt hc]
        exact Nat.lt_trans Nat.zero_lt_one g.one
      · intro p hp; simp [query] at hp
      · intro f
        simp [RosterLog.fresh,query,answer,dispatch,dispatchWith,addsList,transition] at f

theorem probeBounded (B M : Nat) (hG : g.G < B) (a : A) : Bounded u (probe g u) B M a := by
  intro y h i e
  simp only [probe] at e
  split at e
  · cases e
    exact ⟨fun p hp => (by cases hp),hG,Nat.lt_of_le_of_lt (Nat.zero_le _) hG,
      Nat.lt_of_le_of_lt (Nat.zero_le _) hG,⟨Nat.zero_le _,fun x hx => (by cases hx)⟩⟩
  · cases e

theorem probeDistinct (a : A) : Distinct u (probe g u) a := by
  intro y h i e
  simp only [probe] at e
  split at e
  · cases e; exact List.nodup_nil
  · cases e

theorem probeWithin (hc : 1 ≤ u.c) (hL : 2*u.p+5 ≤ u.L) (keys : List Address) (a : A) (w : World) :
    accepted ((source g u (probe g u) fuel time output keys).trial a w).path := by
  have e : selected ((source g u (probe g u) fuel time output keys).trial a w).path = [] ∨
      selected ((source g u (probe g u) fuel time output keys).trial a w).path = [query g u] :=
    probeSelected g u fuel time a w
  unfold accepted replay
  rcases e with e | e <;> rw [e]
  · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  · exact probeFits g u _ hc hL

-- A worked instance with a request: one direct challenge query on the
-- generator, with its representation.
theorem probeSecurity (B M : Nat) (big : 2^512 ≤ B) (add : ∀ P Q, g.add P Q < B) (hG : g.G < B)
    (hc : 1 ≤ u.c) (hL : 2*u.p+5 ≤ u.L) (a : A) :
    let G := (source g u (probe g u) fuel time output (smallKeys B M u.N)).game
      (law g u (probe g u) fuel time output (smallKeys B M u.N)
        (probeWithin g u fuel time output hc hL _))
    G.family.shift (G.family.probability (G.family.realWin a)) ≤
      G.family.probability (fun w => recovered (G.run a w)) :=
  boundedSecurity g u (probe g u) fuel time output B M big add
    (probeWithin g u fuel time output hc hL _) a (probeBounded g u B M hG a)
    (probeDistinct g u a) (fun w _ => probeAdmissible g u fuel time a w)

#print axioms probeSecurity
end
end Audit.Finite.Instance
