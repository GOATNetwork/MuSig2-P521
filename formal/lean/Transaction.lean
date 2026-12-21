import BatchSync
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive
variable {u : Budget}

-- The per-request state is recovered from the simulator's selected input.
def state (k : Kind) : Type :=
  match k with
  | .digest => Audit.Finite.History
  | .binding => Binding.Book
  | .challenge => Challenge.History
  | .roster => RosterLog.Book

def prior (k : Kind) (t : Tape) (xs : List (Input u)) : state k :=
  match k with
  | .digest => collect t xs {} {}
  | .binding => Binding.replayBook t xs {} {}
  | .challenge => Challenge.replayHistory t xs {} {}
  | .roster => RosterLog.replayBook t xs {} {}

def post (k : Kind) (t : Tape) (st : DriverState) (i : Input u) :
    state k → List Comparison :=
  let z := answer t st i
  match k with
  | .digest => fun h => (record t st i z.tag h).checks
  | .binding => fun h => (Binding.observe t st i z h).checks
  | .challenge => fun h => (Challenge.observe t st i z h).checks
  | .roster => fun h => (RosterLog.observe t st i z h).checks

def afterRequest (k : Kind) (t : Tape) (xs : List (Input u)) (i : Input u) :=
  post k t (process t xs) i (prior k t xs)

theorem digestCut (t : Tape) (xs ys : List (Input u)) (st : DriverState) (h : Audit.Finite.History) :
    collect t (xs ++ ys) st h = collect t ys (xs.foldl (stepRequest t) st) (collect t xs st h) := by
  induction xs generalizing st h with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append,collect,List.foldl_cons,ih]

private theorem prefixes (k : Kind) (t : Tape) (xs : List (Input u)) (st : DriverState)
    (h : state k) :
    match k,h with
    | .digest, h => h.checks <+: (collect t xs st h).checks
    | .binding, h => h.checks <+: (Binding.replayBook t xs st h).checks
    | .challenge, h => h.checks <+: (Challenge.replayHistory t xs st h).checks
    | .roster, h => h.checks <+: (RosterLog.replayBook t xs st h).checks := by
  induction xs generalizing st h with
  | nil => cases k <;> exact List.prefix_refl _
  | cons i xs ih =>
    cases k
    all_goals simp only [collect,Binding.replayBook,Challenge.replayHistory,RosterLog.replayBook]
    all_goals apply List.IsPrefix.trans _ (ih _ _)
    all_goals split
    all_goals try exact List.prefix_refl _
    all_goals simp only [record,Binding.observe,Challenge.observe,RosterLog.observe]
    all_goals repeat' first | exact List.prefix_refl _ | exact List.prefix_append _ _ |
      rw [Binding.snapshot] | split | unfold Binding.remember | unfold Binding.register

theorem prefixRows (x : Path u) (k : Kind) (xs ys : List (Input u)) (i : Input u)
    (parts : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0) :
    afterRequest k x.tape xs i <+: Provenance.rows k x := by
  unfold process at live
  cases k
  all_goals
    simp only [Provenance.rows,digestLog,Binding.log,Challenge.log,RosterLog.log,parts,
      digestCut,Binding.cut,Challenge.cut,RosterLog.cut,collect,Binding.replayBook,
      Challenge.replayHistory,RosterLog.replayBook,live,if_true]
  · exact prefixes .digest _ _ _ _
  · exact prefixes .roster _ _ _ _
  · exact prefixes .binding _ _ _ _
  · exact prefixes .challenge _ _ _ _

-- Inputs needed to compare the same transaction at two tables. No
-- comparison indices, sampled words, or target lists occur here.
def Frozen (k : Kind) (q : Address) (t t' : Tape) (st : DriverState) (i : Input u) : Prop :=
  let z := answer t st i
  let z' := answer t' st i
  match k with
  | .digest => (z.tag = .hashW ↔ z'.tag = .hashW) ∧ addsList z.tag = addsList z'.tag ∧
      eligible t i.arg.ps = eligible t' i.arg.ps
  | .binding => z.nested = true ∧ z'.nested = true ∧ addsBind z.tag = 1 ∧
      addsBind z'.tag = 1 ∧
      (∀ h, Binding.register t st i z.tag h = Binding.register t' st i z'.tag h) ∧
      Binding.aggregate t st i z.tag = Binding.aggregate t' st i z'.tag ∧
      t.n = t'.n ∧ t.inv = t'.inv
  | .challenge => ∃ f, t' = {t with challenge := f}
  | .roster => RosterLog.fresh t st i z = true ∧ RosterLog.fresh t' st i z' = true ∧
      t.digest = t'.digest ∧ t.n = t'.n ∧ t.inv = t'.inv ∧ t.log = t'.log ∧
      ∃ j v, (∀ a ∈ RosterLog.columns t i.arg.ps, addr a = q → a.index = j) ∧
        RosterLog.columns t' i.arg.ps =
          (RosterLog.columns t i.arg.ps).map (RosterLog.replaceRaw j v)

theorem localMask (k : Kind) (q : Address) (t t' : Tape) (st : DriverState)
    (i : Input u) (h : state k) (frozen : Frozen k q t t' st i) :
    (post k t st i h).map (tag q) = (post k t' st i h).map (tag q) := by
  cases k with
  | digest =>
    obtain ⟨w,l,e⟩ := frozen
    simp only [post,record,w,l,e]
    split
    · rfl
    · split
      · simp only [List.map_append,List.map_map,Function.comp_def,tag]
      · rfl
  | binding =>
    obtain ⟨a,b,c,d,e,f,n,inv⟩ := frozen
    simp only [post,Binding.observe,a,b,c,d,beq_self_eq_true,Bool.and_self,if_true,
      Binding.snapshot,e,f,List.map_append,List.map_map,Function.comp_def,tag]
    cases t; cases t'
    simp only at n inv
    subst_vars
    rfl
  | challenge =>
    obtain ⟨f,rfl⟩ := frozen
    have same := Challenge.scheduleFixed t st i h f
    have key := congrArg Prod.fst same
    have active := congrArg Prod.snd same
    simp only [Challenge.schedule] at key active
    rw [key] at active
    simp only [post,Challenge.observe,active,key,List.map_append]
    split <;> simp [List.map_map,Function.comp_def,tag]
  | roster =>
    obtain ⟨a,b,d,n,inv,l,j,v,uniq,cols⟩ := frozen
    simp only [post,RosterLog.observe,a,b,RosterLog.unseen,d,cols,List.map_append]
    split
    · rw [rosterMask t _ _ _ v j q uniq]
      cases t; cases t'
      simp only at n inv l
      subst_vars
      rfl
    · rfl

-- Cut just after the transaction at which q is charged. The suffix
-- of the second execution may be arbitrary.
structure Cut (k : Kind) (q : Address) (x y : Path u) where
  xs : List (Input u)
  i : Input u
  left : ∃ ys, selected x = xs ++ i::ys
  right : ∃ ys, selected y = xs ++ i::ys
  live : (process x.tape xs).count.x.out = 0
  driver : process x.tape xs = process y.tape xs
  history : prior k x.tape xs = prior k y.tape xs
  localState : Frozen k q x.tape y.tape (process x.tape xs) i
  last : ∀ z ∈ (Provenance.rows k x).drop (afterRequest k x.tape xs i).length, z.address ≠ q

theorem cutSync {k q} {x y : Path u} (cut : Cut k q x y) :
    Sync q (Provenance.rows k x) (Provenance.rows k y) := by
  obtain ⟨as,ha⟩ := cut.left
  obtain ⟨bs,hb⟩ := cut.right
  obtain ⟨ls,hl⟩ := prefixRows x k cut.xs as cut.i ha cut.live
  obtain ⟨rs,hr⟩ := prefixRows y k cut.xs bs cut.i hb (cut.driver ▸ cut.live)
  have tail := cut.last
  rw [← hl,List.drop_left] at tail
  rw [← hl,← hr]
  apply syncPrefix _ (.stop tail)
  unfold afterRequest
  rw [← cut.driver,← cut.history]
  exact localMask _ _ _ _ _ _ _ cut.localState

namespace Model
variable {A W C : Type} {g : Games A W} {a : A} (p : Model g a C)
def PrefixLaw :=
  ∀ c k t q v, (∃ z ∈ p.journal c k t, z.address = q) →
    Nonempty (Cut k q (g.run a (p.source.embed c t))
      (g.run a (p.source.embed c (put t q v))))

theorem consistent (law : p.PrefixLaw) : p.Consistent := by
  intro c k t q v
  by_cases e : ∃ z ∈ p.journal c k t, z.address = q
  · exact cutSync (Classical.choice (law c k t q v e))
  · exact .stop (fun z hz he => e ⟨z,hz,he⟩)
#print axioms consistent
end Model
end Audit.Finite.Selection
