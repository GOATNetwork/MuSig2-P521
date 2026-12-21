import Joint
namespace Audit.Finite.Adaptive
open Audit.Concrete
variable {K : Type} [DecidableEq K]
abbrev Table (K : Type) := K → Nat

-- One entry for each assignment on the declared finite address set.
def tables (width : K → Nat) : List K → List (Table K)
  | [] => [fun _ => 0]
  | k::ks => (List.range (width k)).flatMap fun v =>
      (tables width ks).map (fun t => put t k v)

private theorem distribute {X Y : Type} (xs : List X) (f g : X → List Y) :
    ((xs.flatMap f) ++ (xs.flatMap g)).Perm (xs.flatMap (fun x => f x ++ g x)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right _).trans
      (by rw [List.append_assoc]; exact ih.append_left _)

private theorem transpose {X Y Z : Type} (xs : List X) (ys : List Y) (f : X → Y → Z) :
    (xs.flatMap (fun x => ys.map (f x))).Perm
      (ys.flatMap (fun y => xs.map (fun x => f x y))) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    apply List.Perm.trans (ih.append_left _)
    rw [List.map_eq_flatMap]
    exact distribute ys (fun y => [f x y]) (fun y => xs.map (fun a => f a y))

def fiber (width : K → Nat) (q : K) (t : Table K) :=
  (List.range (width q)).map (put t q)

theorem partition (width : K → Nat) (ks : List K) (q : K) (mem : q ∈ ks) :
    ∃ bases : List (Table K), (tables width ks).Perm (bases.flatMap (fiber width q)) := by
  induction ks with
  | nil => simp at mem
  | cons k ks ih =>
    by_cases e : q = k
    · subst k
      exact ⟨tables width ks, transpose _ _ (fun v t => put t q v)⟩
    obtain ⟨bs,h⟩ := ih ((List.mem_cons.mp mem).resolve_left e)
    refine ⟨(List.range (width k)).flatMap (fun v => bs.map (fun t => put t k v)),?_⟩
    rw [tables,List.flatMap_assoc]
    generalize List.range (width k) = vs
    induction vs with
    | nil => exact .nil
    | cons v vs hyp =>
      simp only [List.flatMap_cons]
      apply List.Perm.append _ hyp
      apply List.Perm.trans (h.map _)
      have commute (t : Table K) (a : Nat) : put (put t q a) k v = put (put t k v) q a := by
        funext j
        by_cases eq : j = q
        · subst j; simp [put,e]
        · simp [put,eq]
      simp [List.map_flatMap,List.flatMap_map,fiber,List.map_map,Function.comp_def,commute]

abbrev History (K : Type) := List (K × Nat)
abbrev Policy (K : Type) := History K → Option K

-- Newest answer first. Repeated reads use the same table entry.
def run (ask : Policy K) (t : Table K) : Nat → History K
  | 0 => []
  | fuel+1 =>
    let h := run ask t fuel
    match ask h with
    | none => h
    | some k => (k,t k)::h

def fresh (q : K) (h : History K) := ∀ kv ∈ h, kv.1 ≠ q

theorem unchanged (ask : Policy K) (t : Table K) (q : K) (v fuel : Nat)
    (unread : fresh q (run ask t fuel)) :
    run ask (put t q v) fuel = run ask t fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [run] at unread
    simp only [run]
    cases e : ask (run ask t fuel) with
    | none =>
      simp only [e] at unread
      rw [ih unread,e]
    | some k =>
      simp only [e] at unread
      have hk : k ≠ q := unread (k,t k) (by simp)
      have old : fresh q (run ask t fuel) := fun x hx => unread x (by simp [hx])
      rw [ih old,e]
      simp [put,hk]

theorem sameEvent (ask : Policy K) (t : Table K) (q : K) (v fuel : Nat)
    (h : History K) (unread : fresh q h) :
    run ask (put t q v) fuel = h ↔ run ask t fuel = h := by
  constructor
  · intro a
    have e := unchanged ask (put t q v) q (t q) fuel (by rw [a]; exact unread)
    have restore : put (put t q v) q (t q) = t := by
      funext j
      by_cases eq : j = q <;> simp [put,eq]
    rw [restore] at e
    exact e.trans a
  · intro a
    exact (unchanged ask t q v fuel (by rw [a]; exact unread)).trans a

open scoped Classical

private theorem one (m v : Nat) (hv : v < m) :
    mass (List.range m) (fun a => a = v) = 1 := by
  have le := single (List.range m) id (by simp [List.nodup_range]) v
  have pos : 0 < mass (List.range m) (fun a => a = v) := by
    unfold mass
    exact List.length_pos_of_mem (a:=v) (List.mem_filter.mpr ⟨List.mem_range.mpr hv,by simp⟩)
  exact Nat.le_antisymm le pos

theorem balance (width : K → Nat) (ks : List K) (q : K) (mem : q ∈ ks)
    (E : Table K → Prop) (stable : ∀ t v, E (put t q v) ↔ E t)
    (v : Nat) (hv : v < width q) :
    mass (tables width ks) (fun t => E t ∧ t q = v) * width q =
    mass (tables width ks) E := by
  obtain ⟨bs,h⟩ := partition width ks q mem
  have perm (P : Table K → Prop) : mass (tables width ks) P =
      mass (bs.flatMap (fiber width q)) P := (h.filter _).length_eq
  rw [perm,perm E]
  clear perm h
  induction bs with
  | nil => simp [mass]
  | cons t bs ih =>
    rw [List.flatMap_cons,addMass,addMass,Nat.add_mul,ih]
    have eq (a : Nat) : put t q a q = a := by simp [put]
    congr 1
    by_cases ht : E t
    · have o := one (width q) v hv
      unfold mass at *
      simp only [fiber,List.filter_map,List.length_map,Function.comp_def,stable,ht,true_and,eq]
      have a : (List.range (width q)).filter (fun _ => decide True) = List.range (width q) := List.filter_eq_self.mpr (by simp)
      simp only [decide_true] at a ⊢
      rw [a,List.length_range]
      refine Eq.trans ?_ ((congrArg (fun n => n * width q) o).trans (Nat.one_mul _))
      congr 3
      funext x
      exact congrArg (fun d : Decidable (x = v) => @decide _ d) (Subsingleton.elim _ _)
    · have no : ∀ a, ¬ E (put t q a) := fun a h => ht ((stable _ _).mp h)
      unfold mass
      rw [List.filter_eq_nil_iff.mpr (by simp [fiber,no]),
        List.filter_eq_nil_iff.mpr (by simp [fiber,no])]
      simp

-- This equality also handles unreachable histories without dividing by zero.
theorem conditional (width : K → Nat) (ks : List K) (ask : Policy K)
    (fuel : Nat) (h : History K) (q : K) (next : ask h = some q)
    (mem : q ∈ ks) (unread : fresh q h) (v : Nat) (hv : v < width q) :
    mass (tables width ks) (fun t => run ask t fuel = h ∧ t q = v) * width q =
      mass (tables width ks) (fun t => run ask t fuel = h ∧ ask h = some q) := by
  simp only [next,and_true]
  exact balance width ks q mem _ (fun t a => sameEvent ask t q a fuel h unread) v hv

inductive Address where
  | digest (k : LKey)
  | weight (digest point : Nat)
  | binding (k : BKey)
  | challenge (k : CKey)
  | reserve (m : Nat)
  deriving DecidableEq

def alphabet : Address → Nat
  | .digest _ => 2^512
  | .weight .. | .binding _ => 2^528
  | .challenge _ => 2^256
  | .reserve m => m

def withOracles (t : Tape) (f : Table Address) : Tape :=
  {t with digest := fun k => f (.digest k)
          weight := fun d p => f (.weight d p)
          binding := fun k => f (.binding k)
          challenge := fun k => f (.challenge k)}

#print axioms conditional
end Audit.Finite.Adaptive
