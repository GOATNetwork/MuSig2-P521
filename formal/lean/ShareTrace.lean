import SharePorts
namespace Audit.Finite.Rows
open Audit.Concrete
variable {u : Budget}
set_option maxHeartbeats 2000000

def assign (s : DriverState) (k : Nat) (tag : Tag) (f : Nat → Nat) :=
  if tag = .share then put f (s.count.x.delivered+1) k else f

theorem keep {s s' : DriverState} {f} (h : Tracked u s f)
    (d : s'.count.x.delivered = s.count.x.delivered)
    (inc : s.count.x.starts ≤ s'.count.x.starts)
    (nd : s'.live.Nodup)
    (live : ∀ k ∈ s'.live, 0 < k ∧ k ≤ s'.count.x.starts)
    (incl : ∀ k ∈ s'.live, k ≤ s.count.x.starts → k ∈ s.live)
    (same : ∀ a, a ≤ s.count.x.delivered → s'.db.F a = s.db.F a) :
    Tracked u s' f := by
  refine ⟨nd,live,?_,?_,?_⟩
  · intro a p l
    obtain ⟨x,y,z⟩ := h.past a p (by omega)
    exact ⟨x,by omega,fun m => z (incl _ m y)⟩
  · rw [d]; exact h.unique
  · intro a p l
    rw [same a (by omega)]
    exact h.even a p (by omega)

theorem insertShare {s s' : DriverState} {f k} (h : Tracked u s f) (mem : k ∈ s.live)
    (d : s'.count.x.delivered = s.count.x.delivered+1)
    (inc : s'.count.x.starts = s.count.x.starts)
    (live : s'.live = s.live.erase k)
    (same : ∀ a, a ≤ s.count.x.delivered → s'.db.F a = s.db.F a)
    (new : ∀ j, 0 < j → j ≤ u.s → s'.db.F (s.count.x.delivered+1) (2*j) = unit k j) :
    Tracked u s' (put f (s.count.x.delivered+1) k) := by
  have hk := h.live k mem
  have ne (a) (pa : 0 < a) (la : a ≤ s.count.x.delivered) : f a ≠ k :=
    fun e => (h.past a pa la).2.2 (by rw [e]; exact mem)
  constructor
  · rw [live]; exact h.nd.erase _
  · rw [live,inc]; exact fun a m => h.live a (List.mem_of_mem_erase m)
  · intro a pa la
    rw [inc,live]; unfold put; split
    · exact ⟨hk.1,hk.2,h.nd.not_mem_erase⟩
    obtain ⟨x,y,z⟩ := h.past a pa (by omega)
    exact ⟨x,y,fun m => z (List.mem_of_mem_erase m)⟩
  · intro a pa la b pb lb
    unfold put
    split <;> split
    · omega
    · exact fun e => False.elim (ne b pb (by omega) e.symm)
    · exact fun e => False.elim (ne a pa (by omega) e)
    · exact h.unique a pa (by omega) b pb (by omega)
  · intro a pa la
    unfold put; split
    · rename_i e; rw [e]; exact new
    rw [same a (by omega)]
    exact h.even a pa (by omega)

theorem trackUpdate (t : Tape) (s : DriverState) (i : Input u) (f) (h : Tracked u s f) :
    Tracked u (update s i (answer t s i)) (assign s i.arg.k (answer t s i).tag f) := by
  obtain ⟨same,new⟩ := writesF t s i
  have mem : consumes (answer t s i).tag → i.arg.k ∈ s.live :=
    (casesOK t s.db s.live s.count.x.starts s.count.x.delivered i.port i.arg).1
  generalize answer t s i = z at *
  rcases z with ⟨tag,db,ans,keys,nested⟩
  cases tag
  case share => exact insertShare h (mem rfl) rfl rfl rfl same (new rfl)
  case start =>
    apply keep h
    · rfl
    · exact Nat.le_succ _
    · exact List.nodup_cons.mpr ⟨fun m => by have := h.live _ m; omega,h.nd⟩
    · change ∀ k ∈ ((s.count.x.starts+1) :: s.live), 0 < k ∧ k ≤ s.count.x.starts+1
      intro k m; rcases List.mem_cons.mp m with e|e
      · omega
      have := h.live k e; omega
    · intro k m b; rcases List.mem_cons.mp m with e|e
      · omega
      exact e
    · exact same
  all_goals apply keep h
  all_goals first
    | rfl
    | exact Nat.le_refl _
    | exact same
    | exact h.nd
    | exact h.live
    | exact fun _ m _ => m
    | exact h.nd.erase i.arg.k
    | exact fun a m => h.live a (List.mem_of_mem_erase m)
    | exact fun _ m _ => List.mem_of_mem_erase m

def annotate (t : Tape) (xs : List (Input u)) :=
  xs.foldl (fun acc i =>
    let s := acc.1
    let f := acc.2
    (stepRequest t s i, if s.count.x.out = 0 then assign s i.arg.k (answer t s i).tag f else f))
    (({} : DriverState), fun _ : Nat => 0)

theorem annotation (t : Tape) (xs : List (Input u)) :
    (annotate t xs).1 = process t xs ∧ Tracked u (process t xs) (annotate t xs).2 := by
  obtain ⟨ys,rfl⟩ : ∃ ys, xs = ys.reverse := ⟨xs.reverse,by simp⟩
  induction ys with
  | nil =>
    refine ⟨rfl,⟨List.nodup_nil,?_,?_,?_,?_⟩⟩
    · simp [process]
    all_goals intro a pa la; change a ≤ 0 at la; omega
  | cons i ys ih =>
    rw [List.reverse_cons]
    let xs := ys.reverse
    have eq : process t (xs ++ [i]) = stepRequest t (process t xs) i := by simp [process,List.foldl_append]
    rw [eq]
    simp only [annotate,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [ih.1]
    refine ⟨rfl,?_⟩
    unfold stepRequest
    split
    · exact trackUpdate _ _ _ _ ih.2
    · exact ih.2

def replayPorts (x : Path u) (ok : accepted x) :
    Ports u.d (replay x).count.x.delivered (replay x).db.F := by
  let f := (annotate x.tape (selected x)).2
  have h : Tracked u (replay x) f := (annotation _ _).2
  have lim : (replay x).count.x.starts ≤ u.s := ok.2.1
  refine ⟨fun i => 2*f i,?_,?_⟩
  · intro i pi li
    have := h.past i pi li
    dsimp only [Budget.d]; omega
  · intro a pa la i pi li
    have hi := h.past i pi li
    rw [h.even a pa la (f i) hi.1 (by omega)]
    by_cases e : a = i
    · subst a; simp [unit]
    have ne : f i ≠ f a := fun eq => e (h.unique a pa la i pi li eq.symm)
    simp [unit,ne,e]

#print axioms replayPorts
end Audit.Finite.Rows
