import Adaptive
import Slots
namespace Audit.Finite.Adaptive
open Audit.Concrete
variable {K W : Type} [DecidableEq K]

-- Group complete worlds by the address selected for one comparison.
private theorem groupByKey (xs : List W) (key : W → K) (ks : List K)
    (nd : ks.Nodup) (total : ∀ x ∈ xs, key x ∈ ks) :
    (ks.flatMap (fun k => xs.filter (fun x => decide (key x = k)))).Perm xs := by
  induction ks generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons x xs => exact False.elim (List.not_mem_nil (total x (by simp)))
  | cons q ks ih =>
    obtain ⟨hq,hks⟩ := List.nodup_cons.mp nd
    let p := fun x => decide (key x = q)
    have tail := ih (xs.filter fun x => !(p x)) hks (by
      intro x hx
      obtain ⟨a,b⟩ := List.mem_filter.mp hx
      exact (List.mem_cons.mp (total x a)).resolve_left (by simpa [p] using b))
    rw [List.flatMap_cons]
    apply List.Perm.trans _ (List.filter_append_perm p xs)
    apply List.Perm.append_left
    apply List.Perm.trans _ tail
    apply List.Perm.of_eq
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro k hk
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases e : key x = k
    · have ne : k ≠ q := by intro he; exact hq (he ▸ hk)
      simp [p,e,ne]
    · simp [e]

structure Rule (width : K → Nat) (ks : List K) (m : Nat) where
  key : Table K → K
  rhs : Table K → Nat
  mem : ∀ t ∈ tables width ks, key t ∈ ks
  size : ∀ t, width (key t) = m
  fixed : ∀ t v, key (put t (key t) v) = key t ∧ rhs (put t (key t) v) = rhs t

namespace Rule
variable {width : K → Nat} {ks : List K} {m : Nat} (r : Rule width ks m)

theorem stable (q : K) (t : Table K) (v : Nat) :
    r.key (put t q v) = q ↔ r.key t = q := by
  constructor
  · intro h
    have e := (r.fixed (put t q v) (t q)).1
    rw [h] at e
    have restore : put (put t q v) q (t q) = t := by
      funext j
      by_cases eq : j = q <;> simp [put,eq]
    rwa [restore] at e
  · intro h
    have e := (r.fixed t v).1
    rwa [h] at e

def block (t : Table K) : Block (Table K) :=
  ⟨fiber width (r.key t) t,fun u => u (r.key u),r.rhs t⟩

theorem values (t : Table K) :
    (r.block t).rows.map (r.block t).raw = List.range m := by
  simp only [block,fiber,List.map_map,Function.comp_def]
  have e (a : Nat) : put t (r.key t) a (r.key (put t (r.key t) a)) = a := by
    rw [(r.fixed t a).1]; simp [put]
  simp [e,r.size]

theorem slice (q : K) (hq : q ∈ ks) :
    ∃ bs : List (Table K), (bs.flatMap (fun t => (r.block t).rows)).Perm
      ((tables width ks).filter (fun x => decide (r.key x = q))) := by
  obtain ⟨xs,h⟩ := partition width ks q hq
  refine ⟨xs.filter (fun x => decide (r.key x = q)),?_⟩
  apply List.Perm.trans _ (h.symm.filter _)
  clear h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons,List.flatMap_cons,List.filter_append]
    have a : (fiber width q x).filter (fun t => decide (r.key t = q)) =
        if r.key x = q then fiber width q x else [] := by
      split
      · apply List.filter_eq_self.mpr
        intro t ht
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
        simp [r.stable, *]
      · apply List.filter_eq_nil_iff.mpr
        intro t ht
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
        simp [r.stable, *]
    rw [a]
    by_cases e : r.key x = q
    · simp only [e,decide_true,if_true,List.flatMap_cons]
      apply List.Perm.append _ ih
      simp [block,e]
    · simp [e]; exact ih

theorem slices (qs : List K) (sub : ∀ q ∈ qs, q ∈ ks) :
    ∃ bs : List (Table K), (bs.flatMap (fun t => (r.block t).rows)).Perm
      (qs.flatMap fun q => (tables width ks).filter (fun x => decide (r.key x = q))) := by
  induction qs with
  | nil => exact ⟨[],.nil⟩
  | cons q qs ih =>
    obtain ⟨xs,h⟩ := r.slice q (sub _ (by simp))
    obtain ⟨ys,g⟩ := ih (fun x hx => sub _ (by simp [hx]))
    exact ⟨xs ++ ys,by rw [List.flatMap_append,List.flatMap_cons]; exact h.append g⟩

theorem blocks (nd : ks.Nodup) :
    ∃ bs : List (Table K), (bs.flatMap (fun t => (r.block t).rows)).Perm (tables width ks) := by
  obtain ⟨xs,h⟩ := r.slices ks (fun _ hx => hx)
  exact ⟨xs,h.trans (groupByKey _ _ _ nd (fun t ht => r.mem t ht))⟩

def imageBlock (embed : Table K → W) (read : W → Table K) (t : Table K) : Block W :=
  ⟨(r.block t).rows.map embed,fun w => read w (r.key (read w)),r.rhs t⟩

theorem image (nd : ks.Nodup) (embed : Table K → W) (read : W → Table K)
    (left : ∀ t, read (embed t) = t)
    (log : W → List Comparison) (i : Nat)
    (spec : ∀ t z, (log (embed t))[i]? = some z →
      z.raw = t (r.key t) ∧ z.target = r.rhs t) :
    ∃ bs : List (Block W), (bs.flatMap Block.rows).Perm ((tables width ks).map embed) ∧
      ∀ b ∈ bs, (b.rows.map b.raw).Perm (List.range m) ∧
        ∀ w ∈ b.rows, ∀ z, (log w)[i]? = some z → z.raw = b.raw w ∧ z.target = b.target := by
  obtain ⟨xs,h⟩ := r.blocks nd
  refine ⟨xs.map (r.imageBlock embed read),?_,?_⟩
  · simpa [List.flatMap_map,List.map_flatMap,imageBlock,Function.comp_def] using h.map embed
  intro b hb
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
  constructor
  · have e := r.values t
    simp only [imageBlock,List.map_map,Function.comp_def,left]
    exact List.Perm.of_eq e
  intro w hw z hz
  obtain ⟨t',ht',rfl⟩ := List.mem_map.mp hw
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht'
  have a := spec _ _ hz
  simp only [imageBlock,left]
  exact ⟨a.1,a.2.trans (r.fixed t v).2⟩
end Rule

-- Other independent coins, challenger points and fallback worlds can all
-- be included in C. Selection can differ between coins and comparisons.
structure Product (K C W : Type) where
  width : K → Nat
  keys : List K
  distinct : keys.Nodup
  coins : List C
  embed : C → Table K → W
  read : W → Table K
  left : ∀ c t, read (embed c t) = t

variable {C A : Type}
namespace Product
variable (p : Product K C W)

def worlds (cs : List C) :=
  cs.flatMap (fun c => (tables p.width p.keys).map (p.embed c))

structure Index (m : Nat) (log : W → List Comparison) (i : Nat) where
  choose : C → Rule p.width p.keys m
  spec : ∀ c t z, (log (p.embed c t))[i]? = some z →
    z.raw = t ((choose c).key t) ∧ z.target = (choose c).rhs t

theorem combine {m log i} (idx : p.Index m log i) (cs : List C) :
    ∃ bs : List (Block W), (bs.flatMap Block.rows).Perm (p.worlds cs) ∧
      ∀ b ∈ bs, (b.rows.map b.raw).Perm (List.range m) ∧
        ∀ w ∈ b.rows, ∀ z, (log w)[i]? = some z → z.raw = b.raw w ∧ z.target = b.target := by
  induction cs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons c cs ih =>
    obtain ⟨xs,hx,vx⟩ := (idx.choose c).image p.distinct (p.embed c) p.read
      (p.left c) log i (idx.spec c)
    obtain ⟨ys,hy,vy⟩ := ih
    refine ⟨xs ++ ys,?_,?_⟩
    · rw [List.flatMap_append]; exact hx.append hy
    · intro b hb
      exact (List.mem_append.mp hb).elim (vx b) (vy b)

noncomputable def layout {g : Games A W} {k : Kind} {m : Nat} {log : W → List Comparison}
    (law : (p.worlds p.coins).Perm g.xs)
    (idx : ∀ i < slots k (limits g.p), p.Index m log i) :
    Layout g k m log where
  blocks := fun i => if hi : i < slots k (limits g.p) then
    Classical.choose (p.combine (idx i hi) p.coins) else []
  partition := by
    intro i hi
    rw [dif_pos hi]
    exact (Classical.choose_spec (p.combine (idx i hi) p.coins)).1.trans law
  uniform := by
    intro i hi b hb
    rw [dif_pos hi] at hb
    exact ((Classical.choose_spec (p.combine (idx i hi) p.coins)).2 b hb).1
  fixed := by
    intro i hi b hb
    rw [dif_pos hi] at hb
    exact ((Classical.choose_spec (p.combine (idx i hi) p.coins)).2 b hb).2
#print axioms layout
end Product
end Audit.Finite.Adaptive

namespace Audit.Finite.Adaptive
variable {K : Type} [DecidableEq K]

-- Stopping at the first request for a comparison can be represented by
-- a policy that returns none thereafter. The target sees all prior reads.
def fromPolicy {width : K → Nat} {ks : List K} {m : Nat}
    (ask : Policy K) (fuel : Nat) (select : History K → K) (target : History K → Nat)
    (freshAt : ∀ t, fresh (select (run ask t fuel)) (run ask t fuel))
    (domain : ∀ t ∈ tables width ks, select (run ask t fuel) ∈ ks)
    (size : ∀ t, width (select (run ask t fuel)) = m) : Rule width ks m where
  key := fun t => select (run ask t fuel)
  rhs := fun t => target (run ask t fuel)
  mem := domain
  size := size
  fixed := by
    intro t v
    simp only [unchanged ask t _ v fuel (freshAt t),and_self]
#print axioms fromPolicy
end Audit.Finite.Adaptive
