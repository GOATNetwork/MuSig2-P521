import Adaptive
namespace Audit.Finite.Adaptive
open Audit.Concrete
open scoped Classical
variable {K : Type} [DecidableEq K]

-- Sampling on demand. A reader asks for table entries one at a time,
-- each choice depending on the answers so far. In the lazy experiment a
-- fresh address draws a uniform value below its width and a repeated
-- address returns the stored value. `Lazy` lists the transcripts of
-- that experiment and `price` is the reciprocal of a transcript's
-- probability in it: the product of the widths of its fresh draws.
noncomputable def price (width : K → Nat) : History K → Nat
  | [] => 1
  | (k,_)::h => if fresh k h then width k * price width h else price width h

inductive Lazy (width : K → Nat) (ks : List K) (ask : Policy K) : Nat → History K → Prop where
  | zero : Lazy width ks ask 0 []
  | stop {fuel h} : Lazy width ks ask fuel h → ask h = none → Lazy width ks ask (fuel+1) h
  | draw {fuel h k v} : Lazy width ks ask fuel h → ask h = some k → fresh k h →
      k ∈ ks → v < width k → Lazy width ks ask (fuel+1) ((k,v)::h)
  | hit {fuel h k v} : Lazy width ks ask fuel h → ask h = some k → (k,v) ∈ h →
      Lazy width ks ask (fuel+1) ((k,v)::h)

omit [DecidableEq K] in
theorem runLength (ask : Policy K) (t : Table K) (fuel : Nat) :
    (run ask t fuel).length ≤ fuel ∧
      (∀ k, ask (run ask t fuel) = some k → (run ask t fuel).length = fuel) := by
  induction fuel with
  | zero => exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
  | succ fuel ih =>
    simp only [run]
    cases e : ask (run ask t fuel) with
    | none => exact ⟨Nat.le_succ_of_le ih.1,fun k a => by rw [e] at a; cases a⟩
    | some k =>
      have := ih.2 k e
      exact ⟨by simp [this],fun _ _ => by simp [this]⟩

omit [DecidableEq K] in
theorem lazyLength {width : K → Nat} {ks : List K} {ask : Policy K} {fuel : Nat} {h : History K}
    (l : Lazy width ks ask fuel h) :
    h.length ≤ fuel ∧ (∀ k, ask h = some k → h.length = fuel) := by
  induction l with
  | zero => exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
  | stop _ e ih => exact ⟨Nat.le_succ_of_le ih.1,fun k a => by rw [e] at a; cases a⟩
  | draw _ e _ _ _ ih => have := ih.2 _ e; exact ⟨by simp [this],fun _ _ => by simp [this]⟩
  | hit _ e _ ih => have := ih.2 _ e; exact ⟨by simp [this],fun _ _ => by simp [this]⟩

omit [DecidableEq K] in
theorem runEntry (ask : Policy K) (t : Table K) (fuel : Nat) :
    ∀ kv ∈ run ask t fuel, kv.2 = t kv.1 := by
  induction fuel with
  | zero => intro kv m; cases m
  | succ fuel ih =>
    simp only [run]
    cases e : ask (run ask t fuel) with
    | none => exact ih
    | some k =>
      intro kv m
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      · exact ih kv m

theorem stopEvent {width : K → Nat} {ks : List K} {ask : Policy K} {fuel : Nat} {h : History K}
    (l : Lazy width ks ask fuel h) (e : ask h = none) (t : Table K) :
    run ask t (fuel+1) = h ↔ run ask t fuel = h := by
  constructor
  · intro a
    simp only [run] at a
    cases c : ask (run ask t fuel) with
    | none => rw [c] at a; exact a
    | some k =>
      rw [c] at a
      have n := (runLength ask t fuel).2 k c
      have m := (lazyLength l).1
      rw [← a] at m
      simp at m; omega
  · intro a
    simp only [run,a,e]

theorem readEvent {width : K → Nat} {ks : List K} {ask : Policy K} {fuel : Nat} {h : History K}
    (l : Lazy width ks ask fuel h) {k : K} (e : ask h = some k) (v : Nat) (t : Table K) :
    run ask t (fuel+1) = (k,v)::h ↔ run ask t fuel = h ∧ t k = v := by
  constructor
  · intro a
    simp only [run] at a
    cases c : ask (run ask t fuel) with
    | none =>
      rw [c] at a
      have a' : run ask t fuel = (k,v)::h := a
      have m := (runLength ask t fuel).1
      have n := (lazyLength l).2 k e
      rw [a'] at m
      simp at m; omega
    | some k' =>
      rw [c] at a
      have tl : run ask t fuel = h := (List.cons.inj a).2
      rw [tl,e] at c
      cases c
      exact ⟨tl,(Prod.mk.inj (List.cons.inj a).1).2⟩
  · intro a
    simp only [run,a.1,e,a.2]

theorem massIff {W : Type} (xs : List W) (E F : W → Prop) (h : ∀ w, E w ↔ F w) :
    mass xs E = mass xs F := by
  rw [show E = F from funext fun w => propext (h w)]

-- Every transcript of the lazy experiment has the same probability
-- under tables sampled in advance: its share of the tables is 1/price.
theorem lazy (width : K → Nat) (ks : List K) (ask : Policy K) {fuel : Nat} {h : History K}
    (l : Lazy width ks ask fuel h) :
    mass (tables width ks) (fun t => run ask t fuel = h) * price width h =
      (tables width ks).length := by
  induction l with
  | zero =>
    simp [mass,price,run]
  | stop l e ih =>
    rw [massIff _ _ _ (stopEvent l e)]; exact ih
  | @draw fuel h k v l e fr mem hv ih =>
    rw [massIff _ _ _ (readEvent l e v)]
    have c := conditional width ks ask fuel h k e mem fr v hv
    simp only [e,and_true] at c
    simp only [price,if_pos fr]
    rw [← Nat.mul_assoc,c]; exact ih
  | @hit fuel h k v l e mem ih =>
    have nf : ¬ fresh k h := fun f => f (k,v) mem rfl
    simp only [price,if_neg nf]
    have q : ∀ t : Table K, (run ask t fuel = h ∧ t k = v) ↔ run ask t fuel = h := by
      intro t
      refine ⟨fun a => a.1,fun a => ⟨a,?_⟩⟩
      exact (runEntry ask t fuel (k,v) (by rw [a]; exact mem)).symm
    rw [massIff _ _ _ (readEvent l e v),massIff _ _ _ q]
    exact ih

theorem tableBound (width : K → Nat) (ks : List K) :
    ∀ t ∈ tables width ks, ∀ k ∈ ks, t k < width k := by
  induction ks with
  | nil => intro _ _ _ m; cases m
  | cons a ks ih =>
    intro t mt k mk
    simp only [tables,List.mem_flatMap,List.mem_range,List.mem_map] at mt
    obtain ⟨v,hv,t',mt',rfl⟩ := mt
    by_cases e : k = a
    · subst e; simpa [put] using hv
    · simp only [put,if_neg e]
      exact ih t' mt' k ((List.mem_cons.mp mk).resolve_left e)

-- Conversely every transcript under a sampled table is a transcript of
-- the lazy experiment, for a reader that stays inside the address set.
theorem eagerLazy (width : K → Nat) (ks : List K) (ask : Policy K)
    (closed : ∀ h k, ask h = some k → k ∈ ks) (t : Table K) (mt : t ∈ tables width ks)
    (fuel : Nat) : Lazy width ks ask fuel (run ask t fuel) := by
  induction fuel with
  | zero => exact .zero
  | succ fuel ih =>
    simp only [run]
    cases e : ask (run ask t fuel) with
    | none => exact .stop ih e
    | some k =>
      by_cases fr : fresh k (run ask t fuel)
      · exact .draw ih e fr (closed _ _ e) (tableBound width ks t mt k (closed _ _ e))
      · have ex : ∃ kv ∈ run ask t fuel, kv.1 = k := by
          apply Classical.byContradiction
          intro no
          exact fr (fun kv m eq => no ⟨kv,m,eq⟩)
        obtain ⟨⟨k',v⟩,m,rfl⟩ := ex
        have := runEntry ask t fuel _ m
        simp only at this
        subst this
        exact .hit ih e m

-- The law of the transcript is the same in both experiments.
theorem lazyLaw (width : K → Nat) (ks : List K) (ask : Policy K)
    (closed : ∀ h k, ask h = some k → k ∈ ks) (t : Table K) (mt : t ∈ tables width ks)
    (fuel : Nat) :
    mass (tables width ks) (fun t' => run ask t' fuel = run ask t fuel) *
      price width (run ask t fuel) = (tables width ks).length :=
  lazy width ks ask (eagerLazy width ks ask closed t mt fuel)

#print axioms lazy
#print axioms lazyLaw
end Audit.Finite.Adaptive
