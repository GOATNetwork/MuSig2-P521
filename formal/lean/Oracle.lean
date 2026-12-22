import Plain
namespace Audit.Finite
open Audit.Concrete
variable {u : Budget}

-- The solver with the logarithm supplied as an oracle. `withLog t O` is
-- the tape whose logarithm is the function O. `queries x` lists every
-- point at which the run on x applies it: one per delivered share and
-- one per column that the final completion fills in.
def withLog (t : Tape) (O : Nat → Nat) : Tape := {t with log := O}

def pointOf (t : Tape) (i b e : Nat) : Nat :=
  t.add (t.add (t.Y i) (t.mul b (t.Y (i+1)))) (t.mul e (t.Y 1))

def probe (t : Tape) (st : DriverState) (i : Input u) : Result :=
  dispatchWith (pointOf t) t st.db st.live st.count.x.starts st.count.x.delivered i.port i.arg

def word : Answer → Nat
  | .word P => P
  | _ => 0

def asked (t : Tape) (st : DriverState) (i : Input u) : List Nat :=
  if st.count.x.out = 0 ∧ (probe t st i).tag = .share then [word (probe t st i).answer] else []

def signing (t : Tape) : List (Input u) → DriverState → List Nat
  | [], _ => []
  | i::xs, st => asked t st i ++ signing t xs (stepRequest t st i)

def finishing (u : Budget) (t : Tape) (s : DriverState) : List Nat :=
  if s.win then
    let r := s.count.x.delivered+1
    let f := scan t r s.db.F u.d
    if f.h = r then f.missing.reverse.map t.Y else []
  else []

def queries (x : Path u) : List Nat :=
  signing x.tape (selected x) {} ++ finishing u x.tape (replay x)

def reroute (x : Path u) (O : Nat → Nat) : Path u := ⟨withLog x.tape O,x.input,x.time⟩

theorem dispatchLocal (O O' : Nat → Nat) (t : Tape) (s : Ledger) (live : List Nat)
    (a r : Nat) (port : Port) (q : Packet u)
    (h : (dispatchWith (pointOf t) t s live a r port q).tag = .share →
      O (word (dispatchWith (pointOf t) t s live a r port q).answer) =
      O' (word (dispatchWith (pointOf t) t s live a r port q).answer)) :
    dispatchWith (fun i b e => O (pointOf t i b e)) t s live a r port q =
      dispatchWith (fun i b e => O' (pointOf t i b e)) t s live a r port q := by
  cases port
  case finish =>
    simp only [dispatchWith] at h ⊢
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rename_i c1 c2 c3
          have h' := h (by simp [c1,c2,c3])
          simp [c1,c2,c3,word] at h'
          rw [h']
  all_goals rfl

theorem stepLocal (O : Nat → Nat) (t : Tape) (st : DriverState) (i : Input u)
    (h : ∀ P ∈ asked t st i, O P = t.log P) :
    stepRequest (withLog t O) st i = stepRequest t st i ∧
      asked (withLog t O) st i = asked t st i := by
  refine ⟨?_,rfl⟩
  show (if st.count.x.out = 0 then update st i
      (dispatchWith (fun a b e => O (pointOf t a b e)) t st.db st.live st.count.x.starts
        st.count.x.delivered i.port i.arg) else st) =
    (if st.count.x.out = 0 then update st i
      (dispatchWith (fun a b e => t.log (pointOf t a b e)) t st.db st.live st.count.x.starts
        st.count.x.delivered i.port i.arg) else st)
  split
  · rename_i live
    rw [dispatchLocal O t.log]
    intro tg
    exact h _ (by simp [asked,probe,live,tg])
  · rfl

theorem signingLocal (O : Nat → Nat) (t : Tape) (xs : List (Input u)) (st : DriverState)
    (h : ∀ P ∈ signing t xs st, O P = t.log P) :
    xs.foldl (stepRequest (withLog t O)) st = xs.foldl (stepRequest t) st ∧
      signing (withLog t O) xs st = signing t xs st := by
  induction xs generalizing st with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    have a := stepLocal O t st i (fun P m => h P (by simp [signing,m]))
    have b := ih (stepRequest t st i) (fun P m => h P (by simp [signing,m]))
    simp only [List.foldl_cons,signing,a.1,a.2,b.1,b.2,and_self]

theorem completeLocal (O : Nat → Nat) (u : Budget) (t : Tape) (s : DriverState) (js : List Nat)
    (h : ∀ j ∈ js, O (t.Y j) = t.log (t.Y j)) :
    complete u (withLog t O) s js = complete u t s js := by
  unfold complete
  suffices gen : ∀ (l : List Nat) (n : Nat) (F : Matrix), (∀ j ∈ l, O (t.Y j) = t.log (t.Y j)) →
      (l.zipIdx n).foldl (fun F (j,k) => put F (s.count.x.delivered+2+k)
        (fun c => if c = u.p then (withLog t O).log ((withLog t O).Y j) else unit j c)) F =
      (l.zipIdx n).foldl (fun F (j,k) => put F (s.count.x.delivered+2+k)
        (fun c => if c = u.p then t.log (t.Y j) else unit j c)) F from
    gen js.reverse 0 s.db.F (fun j m => h j (by simpa using m))
  intro l
  induction l with
  | nil => intros; rfl
  | cons j l ih =>
    intro n F hl
    simp only [List.zipIdx_cons,List.foldl_cons]
    rw [show (withLog t O).log ((withLog t O).Y j) = t.log (t.Y j) from hl j (by simp)]
    exact ih (n+1) _ (fun k m => hl k (by simp [m]))

theorem finishLocal (O : Nat → Nat) (u : Budget) (t : Tape) (s : DriverState)
    (h : ∀ P ∈ finishing u t s, O P = t.log P) :
    terminalRun u (withLog t O) s = terminalRun u t s ∧
      finishing u (withLog t O) s = finishing u t s := by
  refine ⟨?_,rfl⟩
  unfold terminalRun
  split
  · rename_i w
    show (if (scan t (s.count.x.delivered+1) s.db.F u.d).h = s.count.x.delivered+1 then _ else _) =
      (if (scan t (s.count.x.delivered+1) s.db.F u.d).h = s.count.x.delivered+1 then _ else _)
    split
    · rename_i full
      have e : complete u (withLog t O) s
          (scan (withLog t O) (s.count.x.delivered+1) s.db.F u.d).missing =
          complete u t s (scan t (s.count.x.delivered+1) s.db.F u.d).missing :=
        completeLocal O u t s _ (fun j m => h _ (by
          simp only [finishing,w,if_true,full]
          exact List.mem_map.2 ⟨j,by simpa using m,rfl⟩))
      dsimp only
      rw [e]
      rfl
    · rfl
  · rfl

-- The run reads the oracle only at the listed points: an oracle that
-- agrees with the logarithm there gives the same run, the same output
-- and the same list.
theorem oracleLocal (x : Path u) (O : Nat → Nat)
    (agree : ∀ P ∈ queries x, O P = x.tape.log P) :
    replay (reroute x O) = replay x ∧ outcome (reroute x O) = outcome x ∧
      queries (reroute x O) = queries x := by
  have sel : selected (reroute x O) = selected x := rfl
  have a := signingLocal O x.tape (selected x) {} (fun P m => agree P (by simp [queries,m]))
  have r : replay (reroute x O) = replay x := a.1
  have b := finishLocal O u x.tape (replay x) (fun P m => agree P (by simp [queries,m]))
  refine ⟨r,?_,?_⟩
  · show terminalRun u (withLog x.tape O) (replay (reroute x O)) = _
    rw [r]; exact b.1
  · show signing (withLog x.tape O) (selected x) {} ++
      finishing u (withLog x.tape O) (replay (reroute x O)) = _
    rw [r,a.2,b.2]; rfl

theorem askedCount (t : Tape) (st : DriverState) (i : Input u) :
    (stepRequest t st i).count.x.delivered = st.count.x.delivered + (asked t st i).length := by
  have tg : (probe t st i).tag = (answer t st i).tag := (shareOnly _ _ t _ _ _ _ _ _).1
  unfold stepRequest asked
  rw [tg]
  split
  · rename_i live
    simp only [live,true_and,update,advance,event]
    cases (answer t st i).tag <;> simp [transition]
  · rename_i stop; simp [stop]

theorem signingCount (t : Tape) (xs : List (Input u)) (st : DriverState) :
    (xs.foldl (stepRequest t) st).count.x.delivered =
      st.count.x.delivered + (signing t xs st).length := by
  induction xs generalizing st with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldl_cons,signing,List.length_append]
    rw [ih,askedCount]; omega

-- An accepted run makes at most 2s logarithm calls, fewer than the
-- 2s+1 challenger points.
theorem oracleCalls (x : Path u) (ok : accepted x) :
    (queries x).length ≤ 2*u.s ∧ (queries x).length < u.d := by
  have c : (replay x).count.x.delivered = (signing x.tape (selected x) {}).length := by
    exact (signingCount x.tape (selected x) {}).trans (Nat.zero_add _)
  have le := (logCalls x ok).1
  have f : (finishing u x.tape (replay x)).length + (replay x).count.x.delivered + 1 ≤ u.d ∨
      (finishing u x.tape (replay x)).length = 0 := by
    unfold finishing
    split
    · dsimp only
      split
      · rename_i full
        have sw := scanShape x.tape ((replay x).count.x.delivered+1) (replay x).db.F u.d
        rw [full] at sw
        have := cols sw
        left; simp only [List.length_map,List.length_reverse]; omega
      · right; rfl
    · right; rfl
  have : (queries x).length ≤ 2*u.s := by
    simp only [queries,List.length_append]
    unfold Budget.d at f
    omega
  exact ⟨this,by unfold Budget.d; omega⟩

-- Success in the one-more experiment with every logarithm call counted.
def oracleWin (x : Path u) : Prop := recovered x ∧ (queries x).length < u.d

#print axioms oracleLocal
#print axioms oracleCalls
end Audit.Finite

namespace Audit.Finite.Instance
open Audit.Concrete Audit.Exact Adaptive Domain
open scoped Classical
noncomputable section
variable (g : Group) (u : Budget) {A : Type} (pol : A → Policy u) (fuel time : A → Nat)
  (output : ∀ a, 1 ≤ time a)

-- The reduction inequality with every logarithm call of the solver counted.
theorem oracleSecurity (B M : Nat) (big : 2^512 ≤ B) (add : ∀ P Q, g.add P Q < B)
    (within : ∀ a w, accepted ((source g u pol fuel time output (smallKeys B M u.N)).trial a w).path)
    (a : A) (bd : Bounded u pol B M a) (ds : Distinct u pol a)
    (adm : ∀ w, Sampled g u (smallKeys B M u.N) w →
      Rows.Sessions.Admissible (run g u pol fuel time a w)) :
    let G := (source g u pol fuel time output (smallKeys B M u.N)).game
      (law g u pol fuel time output (smallKeys B M u.N) within)
    G.family.shift (G.family.probability (plainWin g u pol fuel time output (smallKeys B M u.N) a)) ≤
      G.family.probability (fun w => oracleWin (G.run a w)) := by
  have e : (fun w => oracleWin (((source g u pol fuel time output (smallKeys B M u.N)).game
        (law g u pol fuel time output (smallKeys B M u.N) within)).run a w)) =
      (fun w => recovered (((source g u pol fuel time output (smallKeys B M u.N)).game
        (law g u pol fuel time output (smallKeys B M u.N) within)).run a w)) := by
    funext w
    exact propext ⟨fun h => h.1,fun h => ⟨h,(oracleCalls _ (within a w.2)).2⟩⟩
  intro G
  show G.family.shift _ ≤ G.family.probability (fun w => oracleWin (G.run a w))
  rw [show (fun w => oracleWin (G.run a w)) = (fun w => recovered (G.run a w)) from e]
  exact plainSecurity g u pol fuel time output B M big add within a bd ds adm

#print axioms oracleSecurity

end
end Audit.Finite.Instance
