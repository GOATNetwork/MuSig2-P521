import Admissible
import ProductLaw
set_option exponentiation.threshold 600
set_option maxHeartbeats 2000000
namespace Audit.Finite.Instance
open Audit.Concrete Audit.Exact Adaptive
open scoped Classical
noncomputable section

-- A group of order n whose elements are the words below n, with word 0
-- the identity. The logarithm is a function on the proof side only.
structure Group where
  n : Nat
  one : 1 < n
  span : 2^528 ≤ 129*n
  G : Nat
  add : Nat → Nat → Nat
  mul : Nat → Nat → Nat
  inv : Nat → Nat
  log : Nat → Nat
  inverse : ∀ a, a < n → a ≠ 0 → a * inv a % n = 1
  logAdd : ∀ P Q, log (add P Q) = (log P + log Q) % n
  logMul : ∀ b P, log (mul b P) = (b * log P) % n
  small : ∀ P, log P < n
  gen : log G = 1
  zero : log 0 = 0

abbrev World := List Nat × Table Address

def baseTape (g : Group) (y : List Nat) : Tape :=
  ⟨g.n,g.G,g.add,g.mul,g.inv,fun j => y.getD (j-1) 0,g.log,
    fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0⟩

def tape (g : Group) (w : World) : Tape := withOracles (baseTape g w.1) w.2

section Lists
variable {X Y Z : Type}

def dedup [DecidableEq X] : List X → List X
  | [] => []
  | a::l => if a ∈ dedup l then dedup l else a :: dedup l

theorem memDedup [DecidableEq X] (l : List X) (a : X) : a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons b l ih =>
    simp only [dedup]
    split
    · rename_i h
      constructor
      · intro m; exact List.mem_cons_of_mem _ (ih.mp m)
      · intro m
        rcases List.mem_cons.mp m with rfl|m
        · exact h
        · exact ih.mpr m
    · simp [ih]

theorem nodupDedup [DecidableEq X] (l : List X) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i h; exact List.nodup_cons.mpr ⟨h,ih⟩

theorem flatMapPerm (xs : List X) (f g : X → List Y)
    (h : ∀ x ∈ xs, (f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h x (by simp)).append (ih (fun y hy => h y (by simp [hy])))

theorem permFlatMap {xs ys : List X} (f : X → List Y) (h : xs.Perm ys) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => rw [List.flatMap_cons,List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
    simp only [List.flatMap_cons,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ a b => exact a.trans b

theorem distribute (xs : List X) (f g : X → List Y) :
    ((xs.flatMap f) ++ (xs.flatMap g)).Perm (xs.flatMap (fun x => f x ++ g x)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right _).trans
      (by rw [List.append_assoc]; exact ih.append_left _)

theorem swapPerm (xs : List X) (ys : List Y) (f : X → Y → Z) :
    (xs.flatMap (fun x => ys.map (f x))).Perm
      (ys.flatMap (fun y => xs.map (fun x => f x y))) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    apply List.Perm.trans (ih.append_left _)
    rw [List.map_eq_flatMap]
    exact distribute ys (fun y => [f x y]) (fun y => xs.map (fun a => f a y))

theorem flattenFlatMap (xs : List X) (f : X → List (List Y)) :
    (xs.flatMap f).flatten = xs.flatMap (fun x => (f x).flatten) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.flatten_append,ih]

def remove (a : X) : List X → List X
  | [] => []
  | x::xs => if x = a then xs else x :: remove a xs

theorem removePerm (a : X) (l : List X) (h : a ∈ l) : l.Perm (a :: remove a l) := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    simp only [remove]
    split
    · rename_i e; rw [e]
    · rename_i ne
      have m : a ∈ xs := (List.mem_cons.mp h).resolve_left (fun e => ne e.symm)
      exact ((ih m).cons x).trans (List.Perm.swap a x _)

theorem pairsPerm (ys : List X) {xs zs : List X} (h : xs.Perm zs) :
    (pairs ys xs).Perm (pairs ys zs) :=
  flatMapPerm _ _ _ (fun _ _ => h.map _)
end Lists

def letters (n : Nat) := List.range' 1 (n-1) ++ [0]

theorem lettersPerm (n : Nat) (pos : 0 < n) : (letters n).Perm (List.range n) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  rw [List.range_eq_range',List.range'_succ]
  exact List.perm_append_singleton _ _

theorem onesMem (xs : List Nat) (d : Nat) (h : 1 ∈ xs) :
    List.replicate d 1 ∈ vectors xs d := by
  induction d with
  | zero => simp [vectors]
  | succ d ih =>
    exact List.mem_flatMap.mpr ⟨1,h,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem zeroMem (width : Address → Nat) (ks : List Address) (pos : ∀ k ∈ ks, 0 < width k) :
    (fun _ => 0) ∈ tables width ks := by
  induction ks with
  | nil => simp [tables]
  | cons k ks ih =>
    refine List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (pos k (by simp)),
      List.mem_map.mpr ⟨_,ih (fun q hq => pos q (by simp [hq])),?_⟩⟩
    funext j
    simp [put]

-- Blocks of vectors that differ in coordinate j only.
def vblocks (xs : List Nat) : Nat → Nat → List (List (List Nat))
  | 0, _ => []
  | d+1, 0 => (vectors xs d).map (fun v => xs.map (fun x => x :: v))
  | d+1, j+1 => xs.flatMap (fun x => (vblocks xs d j).map (List.map (List.cons x)))

theorem vflat (xs : List Nat) (d j : Nat) (h : j < d) :
    (vblocks xs d j).flatten.Perm (vectors xs d) := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    cases j with
    | zero =>
      simp only [vblocks,vectors,← List.flatMap_def]
      exact swapPerm (vectors xs d) xs (fun v x => x :: v)
    | succ j =>
      simp only [vblocks,vectors,flattenFlatMap,← List.map_flatten]
      exact flatMapPerm _ _ _ (fun x _ => (ih j (by omega)).map _)

theorem vuniform (xs : List Nat) (d j : Nat) :
    ∀ b ∈ vblocks xs d j, b.map (fun v => v.getD j 0) = xs := by
  induction d generalizing j with
  | zero => intro b hb; simp [vblocks] at hb
  | succ d ih =>
    cases j with
    | zero =>
      intro b hb
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      simp [List.map_map,Function.comp_def]
    | succ j =>
      intro b hb
      obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hb
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      rw [List.map_map]
      exact ih j c hc

theorem flatMapFlatten {X Y : Type} (xs : List (List X)) (f : X → List Y) :
    xs.flatten.flatMap f = xs.flatMap (fun b => b.flatMap f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatten_cons,List.flatMap_append,List.flatMap_cons,ih]

def reserves : List Address := [.reserve (2^512),.reserve (2^256),.reserve (2^528)]

-- The sampled domain: the declared addresses and one unused cell for
-- each alphabet.
def domain (keys : List Address) :=
  dedup (keys.filter (fun k => decide (0 < alphabet k)) ++ reserves)

theorem domainPos (keys : List Address) : ∀ k ∈ domain keys, 0 < alphabet k := by
  intro k hk
  rcases List.mem_append.mp ((memDedup _ _).mp hk) with a|b
  · simpa using (List.mem_filter.mp a).2
  · simp only [reserves,List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with rfl|rfl|rfl <;> exact Nat.two_pow_pos _

variable (g : Group) (u : Budget) {A : Type} (pol : A → Policy u) (fuel time : A → Nat)
  (output : ∀ a, 1 ≤ time a) (keys : List Address)

def all : List World :=
  (vectors (letters g.n) u.d).flatMap
    (fun y => (tables alphabet (domain keys)).map (Prod.mk y))

def seed : World := (List.replicate u.d 1,fun _ => 0)

theorem seedMem : seed u ∈ all g u keys := by
  have one : 1 ∈ letters g.n := by
    have := g.one
    simp [letters]; omega
  exact List.mem_flatMap.mpr ⟨_,onesMem _ _ one,
    List.mem_map.mpr ⟨_,zeroMem _ _ (domainPos keys),rfl⟩⟩

-- Worlds are a vector of challenger points and a table on the domain.
-- The adversary is a deterministic policy on the answer history.
def source : Source A World where
  u := u
  n := g.n
  positive := Nat.lt_trans Nat.zero_lt_one g.one
  span := g.span
  seed := seed u
  rest := remove (seed u) (all g u keys)
  tape := tape g
  order := fun _ => rfl
  secret := fun w => ⟨fun j => g.log ((tape g w).Y j),fun _ => rfl,g.logAdd,g.logMul⟩
  policy := fun a _ => pol a
  time := time
  output := output
  fuel := fuel

theorem basePerm : (source g u pol fuel time output keys).base.Perm (all g u keys) :=
  (removePerm _ _ (seedMem g u keys)).symm

def wblocks (j : Nat) : List (List World) :=
  (vblocks (letters g.n) u.d j).flatMap (fun b =>
    (tables alphabet (domain keys)).map (fun t => b.map (fun y => (y,t))))

def law (within : ∀ a w, accepted ((source g u pol fuel time output keys).trial a w).path) :
    (source g u pol fuel time output keys).Law where
  first := by
    simp [Source.ok,source,seed,tape,withOracles,baseTape,List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
    intro i hi
    simp [hi]
  within := within
  blocks := wblocks g u keys
  partition := by
    intro j hj
    refine List.Perm.trans ?_ (basePerm g u pol fuel time output keys).symm
    unfold wblocks all
    rw [flattenFlatMap]
    refine List.Perm.trans (flatMapPerm _ _
      (fun b => b.flatMap (fun y => (tables alphabet (domain keys)).map (Prod.mk y))) ?_) ?_
    · intro b _
      rw [← List.flatMap_def]
      exact swapPerm (tables alphabet (domain keys)) b (fun t y => (y,t))
    · rw [← flatMapFlatten]
      exact permFlatMap _ (vflat _ _ _ hj)
  uniform := by
    intro j hj b hb
    obtain ⟨vb,hvb,h⟩ := List.mem_flatMap.mp hb
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    rw [List.map_map]
    change (vb.map (fun y => y.getD j 0)).Perm (List.range g.n)
    rw [vuniform _ _ _ vb hvb]
    exact lettersPerm _ (Nat.lt_trans Nat.zero_lt_one g.one)

theorem groupLaws (w : World) : Rows.GroupLaws (tape g w) u :=
  ⟨⟨g.one,g.inverse,fun _ _ _ => g.small _⟩,g.gen,g.zero⟩

def run (a : A) (w : World) : Path u :=
  Selection.execute (tape g w) (pol a) (fuel a) (time a)

def Sampled (w : World) :=
  w.1 ∈ vectors (letters g.n) u.d ∧ w.2 ∈ tables alphabet (domain keys)

-- Every address the adversary's comparisons charge lies in the declared
-- list, on each sampled world.
def Covered (a : A) :=
  ∀ w, Sampled g u keys w → ∀ k, ∀ z ∈ Provenance.rows k (run g u pol fuel time a w),
    z.address ∈ keys

-- A fresh eligible roster never repeats a key name. This is asked on
-- every table, since the selection argument resamples single cells.
def DistinctNames (a : A) :=
  ∀ y ∈ vectors (letters g.n) u.d, ∀ (t : Table Address) (xs ys : List (Input u)) (i : Input u),
    let x := run g u pol fuel time a (y,t)
    selected x = xs ++ i::ys → (process x.tape xs).count.x.out = 0 →
    RosterLog.fresh x.tape (process x.tape xs) i (answer x.tape (process x.tape xs) i) →
    (names i.arg.ps).Nodup

def coinList : List (World × List Nat) :=
  (source g u pol fuel time output keys).good.flatMap
    (fun f => (vectors (letters g.n) u.d).map (Prod.mk f))

abbrev Coin := {c : World × List Nat // c ∈ coinList g u pol fuel time output keys}

theorem sampledOf (within : ∀ a w, accepted ((source g u pol fuel time output keys).trial a w).path)
    (w : World × World)
    (hw : w ∈ ((source g u pol fuel time output keys).game
      (law g u pol fuel time output keys within)).xs) : Sampled g u keys w.2 := by
  rw [Source.support] at hw
  obtain ⟨f,_,h⟩ := List.mem_flatMap.mp hw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  have m := (basePerm g u pol fuel time output keys).mem_iff.mp hb
  obtain ⟨y,hy,h'⟩ := List.mem_flatMap.mp m
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h'
  exact ⟨hy,ht⟩

def model (within : ∀ a w, accepted ((source g u pol fuel time output keys).trial a w).path)
    (a : A) (cover : Covered g u pol fuel time keys a) :
    Selection.Model ((source g u pol fuel time output keys).game
      (law g u pol fuel time output keys within)) a (Coin g u pol fuel time output keys) where
  source := {
    width := alphabet
    keys := domain keys
    distinct := nodupDedup _
    coins := (coinList g u pol fuel time output keys).attach
    embed := fun c t => (c.1.1,(c.1.2,t))
    read := fun w => w.2.2
    left := fun _ _ => rfl }
  alphabetOK := rfl
  law := by
    rw [Source.support]
    refine List.Perm.trans (List.Perm.of_eq ?_)
      (pairsPerm _ (basePerm g u pol fuel time output keys).symm)
    have e : Product.worlds (K := Address) (W := World × World)
        ⟨alphabet,domain keys,nodupDedup _,(coinList g u pol fuel time output keys).attach,
          fun c t => (c.1.1,(c.1.2,t)),fun w => w.2.2,fun _ _ => rfl⟩
        (coinList g u pol fuel time output keys).attach =
        (coinList g u pol fuel time output keys).flatMap
          (fun c => (tables alphabet (domain keys)).map (fun t => (c.1,(c.2,t)))) := by
      simp only [Product.worlds]
      conv => rhs; rw [← List.attach_map_subtype_val (coinList g u pol fuel time output keys)]
      rw [List.flatMap_map]
    rw [e]
    simp only [coinList,pairs,all,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,
      List.map_map,Function.comp_def]
  base := fun c => baseTape g c.1.2
  policy := fun _ => pol a
  fuel := fuel a
  simulation := fun _ _ => rfl
  support := by
    intro c t ht k z hz
    obtain ⟨f,_,h⟩ := List.mem_flatMap.mp c.2
    obtain ⟨y,hy,e⟩ := List.mem_map.mp h
    have mem := cover (c.1.2,t) ⟨by rw [← e]; exact hy,ht⟩ k z hz
    have alpha := (Provenance.allRows k _ z hz).2.1
    have pos : 0 < Provenance.width k := by cases k <;> exact Nat.two_pow_pos _
    exact (memDedup _ _).mpr (List.mem_append.mpr (.inl (List.mem_filter.mpr
      ⟨mem,by rw [alpha]; simpa using pos⟩)))
  unused := by
    intro k
    apply (memDedup _ _).mpr
    cases k <;> simp [reserves,Provenance.width]

theorem distinctOf (within : ∀ a w, accepted ((source g u pol fuel time output keys).trial a w).path)
    (a : A) (cover : Covered g u pol fuel time keys a)
    (nd : DistinctNames g u pol fuel time a) :
    (model g u pol fuel time output keys within a cover).Distinct := by
  intro c t xs ys i x part live init
  obtain ⟨f,_,h⟩ := List.mem_flatMap.mp c.2
  obtain ⟨y,hy,e⟩ := List.mem_map.mp h
  exact nd c.1.2 (by rw [← e]; exact hy) t xs ys i part live init

def evidence (within : ∀ a w, accepted ((source g u pol fuel time output keys).trial a w).path)
    (a : A) (cover : Covered g u pol fuel time keys a)
    (nd : DistinctNames g u pol fuel time a)
    (adm : ∀ w, Sampled g u keys w → Rows.Sessions.Admissible (run g u pol fuel time a w)) :=
  Source.admissibleEvidence _ _ a (model g u pol fuel time output keys within a cover)
    (distinctOf g u pol fuel time output keys within a cover nd)
    (fun w _ => groupLaws g u w.2)
    (fun w hw => adm w.2 (sampledOf g u pol fuel time output keys within w hw))

-- The reduction inequality for a group, a deterministic adversary policy
-- within budget, a declared finite oracle domain and admissible requests.
-- No product model, source law or fact about a trace is taken as input.
theorem security (within : ∀ a w, accepted ((source g u pol fuel time output keys).trial a w).path)
    (a : A) (cover : Covered g u pol fuel time keys a)
    (nd : DistinctNames g u pol fuel time a)
    (adm : ∀ w, Sampled g u keys w → Rows.Sessions.Admissible (run g u pol fuel time a w)) :
    let G := (source g u pol fuel time output keys).game (law g u pol fuel time output keys within)
    G.family.shift (G.family.probability (G.family.realWin a)) ≤
      G.family.probability (fun w => recovered (G.run a w)) :=
  Source.productReduction _ _ a (evidence g u pol fuel time output keys within a cover nd adm)

#print axioms security

-- The threshold statement of Corollary 1 for this instance. The work
-- assumption on the solver is its only hypothesis about hardness.
theorem corollary (T : Nat)
    (within : ∀ a w, accepted ((source g u pol fuel time output keys).trial a w).path)
    (cover : ∀ a, Covered g u pol fuel time keys a)
    (nd : ∀ a, DistinctNames g u pol fuel time a)
    (adm : ∀ a w, Sampled g u keys w → Rows.Sessions.Admissible (run g u pol fuel time a w)) :
    let G := (source g u pol fuel time output keys).game (law g u pol fuel time output keys within)
    (∀ a n, n < T → (∀ w, budgetedCost (G.run a w) ≤ n) →
      ¬ G.family.shift G.family.half ≤ G.family.probability (fun w => success (G.run a w))) →
    let game := familyGame G.family
    let U := max 1 (T - overhead G.budget)
    AtThreshold game U ∧
    (∀ k, 2^k + overhead G.budget ≤ T → AtThreshold game (2^k)) ∧
    ((¬ ∃ n, Qualifies game n) ∨
    ∃ t, Qualifies game t ∧ AtThreshold game t ∧ U ≤ t ∧ U.log2 ≤ t.log2) :=
  fun hard => Games.corollary _ T (fun a => Source.evidence _ _ a (Source.fromProduct _ _ a
    (evidence g u pol fuel time output keys within a (cover a) (nd a) (adm a)))) hard

#print axioms corollary

-- The hypotheses are satisfiable: the adversary that asks nothing meets
-- all four, for every group and budget.
def idle : A → Policy u := fun _ _ _ => none

theorem idleInput (a : A) (w : World) :
    (run g u (idle u) fuel time a w).input = [] := by
  simp only [run,Selection.execute,idle]
  cases fuel a <;> simp [play,idle] <;> split <;> rfl

theorem idleSelected (a : A) (w : World) :
    selected (run g u (idle u) fuel time a w) = [] := by
  simp only [selected,idleInput]; split <;> rfl

theorem idleWithin (a : A) (w : World) :
    accepted ((source g u (idle u) fuel time output keys).trial a w).path := by
  have e : selected ((source g u (idle u) fuel time output keys).trial a w).path = [] :=
    idleSelected g u fuel time a w
  simp only [accepted,replay,e,process,List.foldl_nil,Budget.Fits]
  exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem idleCovered (a : A) : Covered g u (idle u) fuel time keys a := by
  intro w _ k z hz
  cases k <;>
    simp [Provenance.rows,digestLog,RosterLog.log,Binding.log,Challenge.log,idleSelected,
      collect,RosterLog.replayBook,Binding.replayBook,Challenge.replayHistory] at hz

theorem idleDistinct (a : A) : DistinctNames g u (idle u) fuel time a := by
  intro y _ t xs ys i x part
  have e := idleSelected g u fuel time a (y,t)
  rw [show selected x = [] from e] at part
  exact absurd part (by simp)

theorem idleAdmissible (a : A) (w : World) :
    Rows.Sessions.Admissible (run g u (idle u) fuel time a w) := by
  intro xs ys i part
  rw [idleSelected] at part
  exact absurd part (by simp)

theorem idleSecurity (a : A) :
    let G := (source g u (idle u) fuel time output keys).game
      (law g u (idle u) fuel time output keys (idleWithin g u fuel time output keys))
    G.family.shift (G.family.probability (G.family.realWin a)) ≤
      G.family.probability (fun w => recovered (G.run a w)) :=
  security g u (idle u) fuel time output keys (idleWithin g u fuel time output keys) a
    (idleCovered g u fuel time keys a) (idleDistinct g u fuel time a)
    (fun w _ => idleAdmissible g u fuel time a w)
#print axioms idleSecurity
end
end Audit.Finite.Instance
