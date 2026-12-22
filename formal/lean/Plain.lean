import OneMore
namespace Audit.Finite.Plain
open Audit.Concrete
variable {u : Budget}

-- The aggregate key and honest weight of a list, computed from the
-- oracles with no table of earlier results.
def step (t : Tape) (h : Nat) (a : Nat × Nat) (x : Nat × Nat) : Nat × Nat :=
  let w := if x.2 = 1 then 1 else t.weight h x.1 % t.n
  (t.add a.1 (t.mul w x.1),if x.1 == t.Y 1 then w else a.2)

def aggregate (t : Tape) (key : List Nat) : Nat × Nat :=
  if key.contains (t.Y 1) then key.zipIdx.foldl (step t (t.digest key)) (0,0) else (0,0)

def record (t : Tape) (U V Q : Nat) (m : Msg) : Record :=
  let b := t.binding (U,V,Q,m) % t.n
  let R := t.add U (t.mul b V)
  ⟨R,b,t.challenge (R,Q,m)⟩

-- One request of the experiment of the paper: tag, answer and the new
-- set of delivered pairs. No ledger of earlier oracle results is used.
def result (share : Nat → Nat → Nat → Nat) (t : Tape) (sent : LKey → Msg → Bool)
    (live : List Nat) (a : Nat) (port : Port) (q : Packet u) : Tag × Answer × (LKey → Msg → Bool) :=
  let key := names q.ps
  let g := aggregate t key
  match port with
  | .start => (.start,.pair (a+1) (t.Y (2*a+2)) (t.Y (2*a+3)),sent)
  | .list => (.hashL,.word (t.digest key),sent)
  | .weight => (.hashW,.word (t.weight q.k q.Q),sent)
  | .bind => (.hashB,.word (t.binding (q.U.x,q.V.x,q.Q,q.m)),sent)
  | .chal => (.hashC,.word (t.challenge (q.U.x,q.Q,q.m)),sent)
  | .finish =>
    if q.k ∉ live then (.dead,.error,sent) else
    if !eligible t q.ps || g.1 == 0 || q.U.x == 0 || q.V.x == 0 then (.before,.error,sent) else
    let z := record t q.U.x q.V.x g.1 q.m
    if z.R = 0 then (.after,.error,sent) else
    (.share,.word (share (2*q.k) z.b ((g.2*z.c)%t.n)),put sent key (put (sent key) q.m true))
  | .output =>
    if !eligible t q.ps || g.1 == 0 || q.U.x == 0 || sent key q.m then (.outEarly,.lose,sent) else
    let c := t.challenge (q.U.x,g.1,q.m)
    if t.mul q.sig t.G != t.add q.U.x (t.mul c g.1) then (.outFail,.lose,sent)
    else (.outWin,.win,sent)

-- Every stored result equals its recomputation from the oracles.
structure Coherent (t : Tape) (s : Ledger) : Prop where
  lists : ∀ key l, s.lists key = some l → (l.Q,l.alpha) = aggregate t key
  bindings : ∀ U V Q m z, s.bindings (U,V,Q,m) = some z → z = record t U V Q m

theorem foldStep (t : Tape) (h : Nat) (ps : List Point) (k : Nat) (a : Roster) :
    let r := (ps.zipIdx k).foldl (fun (a : Roster) (x : Point × Nat) =>
      match x with
      | (P,i) =>
        let w := if i = 1 then 1 else t.weight h P.x % t.n
        let honest := P.x == t.Y 1
        let z := if honest then unit 1 else P.v
        (⟨t.add a.Q (t.mul w P.x),fun j => (a.v j + w*z j)%t.n,
          if honest then w else a.alpha⟩ : Roster)) a
    (r.Q,r.alpha) = ((names ps).zipIdx k).foldl (step t h) (a.Q,a.alpha) := by
  induction ps generalizing k a with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.zipIdx_cons,List.foldl_cons,names,List.map_cons]
    exact ih (k+1) _

theorem rosterPlain (t : Tape) (s : Ledger) (ok : Coherent t s) (ps : List Point) :
    let z := roster t s ps
    Coherent t z.1 ∧ (z.2.1.Q,z.2.1.alpha) = aggregate t (names ps) ∧ z.1.sent = s.sent ∧
      z.1.bindings = s.bindings := by
  cases e : s.lists (names ps) with
  | some l =>
    simp only [roster,e]
    exact ⟨ok,ok.lists _ _ e,by simp,by simp⟩
  | none =>
    simp only [roster,e]
    have q : ∀ r : Roster, r = (if eligible t ps then
        ps.zipIdx.foldl (fun (a : Roster) (x : Point × Nat) =>
          match x with
          | (P,i) =>
            let w := if i = 1 then 1 else t.weight (t.digest (names ps)) P.x % t.n
            let honest := P.x == t.Y 1
            let z := if honest then unit 1 else P.v
            (⟨t.add a.Q (t.mul w P.x),fun j => (a.v j + w*z j)%t.n,
              if honest then w else a.alpha⟩ : Roster)) ⟨0,fun _ => 0,0⟩
        else ⟨0,fun _ => 0,0⟩) → (r.Q,r.alpha) = aggregate t (names ps) := by
      intro r hr
      subst hr
      unfold aggregate eligible
      split
      · exact foldStep t _ ps 0 _
      · rfl
    refine ⟨⟨?_,ok.bindings⟩,q _ rfl,by simp,by simp⟩
    intro key l hl
    simp only [put] at hl
    split at hl
    · rename_i h; cases hl; subst h; exact q _ rfl
    · exact ok.lists key l hl

theorem challengeSame (t : Tape) (s : Ledger) (R : Point) (Q : Nat) (m : Msg) :
    let z := challenge t s R Q m
    z.2.1 = t.challenge (R.x,Q,m) ∧ z.1.lists = s.lists ∧ z.1.bindings = s.bindings ∧
      z.1.sent = s.sent := by
  cases e : s.first (R.x,Q,m) <;> simp [challenge,e]

theorem bindingPlain (t : Tape) (s : Ledger) (ok : Coherent t s) (U V : Point) (Q : Nat) (m : Msg) :
    let z := binding t s U V Q m
    Coherent t z.1 ∧ z.2.1 = record t U.x V.x Q m ∧ z.1.sent = s.sent := by
  cases e : s.bindings (U.x,V.x,Q,m) with
  | some r =>
    simp only [binding,e]
    exact ⟨ok,ok.bindings _ _ _ _ _ e,by simp⟩
  | none =>
    have c := challengeSame t s ⟨t.add U.x (t.mul (t.binding (U.x,V.x,Q,m) % t.n) V.x),
      fun j => (U.v j + t.binding (U.x,V.x,Q,m) % t.n*V.v j)%t.n⟩ Q m
    simp only at c
    simp only [binding,e,c.1]
    refine ⟨⟨?_,?_⟩,rfl,c.2.2.2⟩
    · intro key l hl
      exact ok.lists key l (by simpa [c.2.1] using hl)
    · intro U' V' Q' m' z hz
      simp only [put] at hz
      split at hz
      · rename_i h; cases hz; cases h; rfl
      · exact ok.bindings _ _ _ _ _ (by simpa [c.2.2.1] using hz)

theorem dispatchPlain (share : Nat → Nat → Nat → Nat) (t : Tape) (s : Ledger) (ok : Coherent t s)
    (live : List Nat) (a r : Nat) (port : Port) (q : Packet u) :
    let z := dispatchWith share t s live a r port q
    (z.tag,z.answer,z.ledger.sent) = result share t s.sent live a port q ∧ Coherent t z.ledger := by
  have ro := rosterPlain t s ok q.ps
  simp only at ro
  obtain ⟨rc,rq,rs,rb⟩ := ro
  have rQ : (roster t s q.ps).2.1.Q = (aggregate t (names q.ps)).1 := congrArg Prod.fst rq
  have rA : (roster t s q.ps).2.1.alpha = (aggregate t (names q.ps)).2 := congrArg Prod.snd rq
  cases port
  · exact ⟨rfl,ok⟩
  · have bi := bindingPlain t (roster t s q.ps).1 rc q.U q.V (aggregate t (names q.ps)).1 q.m
    simp only at bi
    obtain ⟨bc,br,bs⟩ := bi
    simp only [dispatchWith,result,rQ,rA]
    split
    · exact ⟨rfl,ok⟩
    · split
      · exact ⟨by rw [rs],rc⟩
      · simp only [br]
        split
        · exact ⟨by rw [bs,rs],bc⟩
        · refine ⟨by simp only [bs,rs],⟨bc.lists,bc.bindings⟩⟩
  · exact ⟨by simp only [dispatchWith,result,rs],rc⟩
  · exact ⟨rfl,ok⟩
  · have bi := bindingPlain t s ok q.U q.V q.Q q.m
    simp only at bi
    exact ⟨by simp only [dispatchWith,result,bi.2.2],bi.1⟩
  · have c := challengeSame t s q.U q.Q q.m
    simp only at c
    refine ⟨by simp only [dispatchWith,result,c.1,c.2.2.2],⟨?_,?_⟩⟩
    · intro key l hl
      exact ok.lists key l (by simpa [dispatchWith,c.2.1] using hl)
    · intro U V Q m z hz
      exact ok.bindings _ _ _ _ _ (by simpa [dispatchWith,c.2.2.1] using hz)
  · have c := challengeSame t (roster t s q.ps).1 q.U (aggregate t (names q.ps)).1 q.m
    simp only at c
    simp only [dispatchWith,result,rQ,rA,rs]
    split
    · exact ⟨by simp only [rs],rc⟩
    · simp only [c.1]
      have co : Coherent t (challenge t (roster t s q.ps).1 q.U (aggregate t (names q.ps)).1 q.m).1 :=
        ⟨fun key l hl => rc.lists key l (by rw [c.2.1] at hl; exact hl),
         fun U V Q m z hz => rc.bindings _ _ _ _ _ (by rw [c.2.2.1] at hz; exact hz)⟩
      split
      · exact ⟨by simp only [c.2.2.2,rs],co⟩
      · exact ⟨by simp only [c.2.2.2,rs],⟨co.lists,co.bindings⟩⟩

-- State of the experiment: live sessions, delivered pairs, the answers
-- so far and the win bit.
structure State where
  live : List Nat := []
  starts : Nat := 0
  out : Nat := 0
  sent : LKey → Msg → Bool := fun _ _ => false
  answers : List Answer := []
  win : Bool := false

def next (p : State) (k : Nat) (z : Tag × Answer × (LKey → Msg → Bool)) : State :=
  ⟨mutate p.live p.starts k z.1,p.starts + (if z.1 = .start then 1 else 0),
    if terminal z.1 then 1 else p.out,z.2.2,z.2.1 :: p.answers,z.1 == .outWin⟩

def respond (t : Tape) (share : Nat → Nat → Nat → Nat) (p : State) (i : Input u) : State :=
  if p.out = 0 then next p i.arg.k (result share t p.sent p.live p.starts i.port i.arg) else p

def play (t : Tape) (share : Nat → Nat → Nat → Nat) (ask : Policy u) :
    Nat → State → List (Input u) × State
  | 0, p => ([],p)
  | fuel+1, p =>
    if p.out = 0 then
      match ask (t.Y 1) p.answers with
      | none => ([],p)
      | some i =>
        let z := play t share ask fuel (respond t share p i)
        (i::z.1,z.2)
    else ([],p)

structure Rel (t : Tape) (st : DriverState) (p : State) : Prop where
  live : st.live = p.live
  starts : st.count.x.starts = p.starts
  out : st.count.x.out = p.out
  sent : st.db.sent = p.sent
  answers : st.answers = p.answers
  win : st.win = p.win
  coherent : Coherent t st.db

theorem counts (c : Work) (a : Event) :
    (advance c a).x.starts = c.x.starts + (if a.tag = .start then 1 else 0) ∧
    (advance c a).x.out = if terminal a.tag then 1 else c.x.out := by
  cases h : a.tag <;> simp [advance,transition,terminal,h]

theorem respondRel (t : Tape) (share : Nat → Nat → Nat → Nat) (st : DriverState) (p : State)
    (i : Input u) (r : Rel t st p) :
    Rel t (Audit.Finite.respond t share st i) (respond t share p i) := by
  unfold Audit.Finite.respond respond
  rw [← r.out]
  split
  · have d := dispatchPlain share t st.db r.coherent st.live st.count.x.starts
      st.count.x.delivered i.port i.arg
    simp only at d
    obtain ⟨e,co⟩ := d
    rw [← r.sent,← r.live,← r.starts,← e]
    have c := counts st.count (event i.port i.arg (overheadWords i)
      (dispatchWith share t st.db st.live st.count.x.starts st.count.x.delivered i.port i.arg))
    refine ⟨?_,?_,?_,rfl,?_,rfl,co⟩
    · show mutate st.live st.count.x.starts _ _ = mutate p.live p.starts _ _
      rw [r.live,r.starts]
    · show _ = p.starts + _
      rw [← r.starts]; exact c.1
    · show _ = if terminal _ then 1 else p.out
      rw [← r.out]; exact c.2
    · show _ :: st.answers = _ :: p.answers
      rw [r.answers]
  · exact r

theorem playRel (t : Tape) (share : Nat → Nat → Nat → Nat) (ask : Policy u) (n : Nat)
    (st : DriverState) (p : State) (r : Rel t st p) :
    (Audit.Finite.play t share ask n st).1 = (play t share ask n p).1 ∧
    Rel t (Audit.Finite.play t share ask n st).2 (play t share ask n p).2 := by
  induction n generalizing st p with
  | zero => exact ⟨rfl,r⟩
  | succ n ih =>
    simp only [Audit.Finite.play,play]
    rw [← r.out,← r.answers]
    split
    · cases h : ask (t.Y 1) st.answers with
      | none => exact ⟨rfl,r⟩
      | some i =>
        have g := ih _ _ (respondRel t share st p i r)
        exact ⟨by simp only [g.1],g.2⟩
    · exact ⟨rfl,r⟩

-- The experiment of the paper and the ledger-based experiment used in
-- the proofs give the adversary the same answers and the same win bit.
theorem realPlain (v : Trial u) :
    let p := (play v.t (scalarShare v.secret) v.policy v.fuel {}).2
    v.real.answers = p.answers ∧ v.real.win = p.win ∧
    (Audit.Finite.play v.t (scalarShare v.secret) v.policy v.fuel {}).1 =
      (play v.t (scalarShare v.secret) v.policy v.fuel {}).1 := by
  have init : Rel v.t ({} : DriverState) ({} : State) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨fun _ _ h => (by cases h),fun _ _ _ _ _ h => (by cases h)⟩⟩
  have h := playRel v.t (scalarShare v.secret) v.policy v.fuel _ _ init
  exact ⟨h.2.answers,h.2.win,h.1⟩

#print axioms realPlain
end Audit.Finite.Plain

namespace Audit.Finite
open Audit.Concrete Audit.Exact
variable {u : Budget}

-- The share function is consulted only on a step that delivers a share.
-- The tag of a step does not depend on it, and a step with another tag
-- is the same for every share function.
theorem shareOnly (f g : Nat → Nat → Nat → Nat) (t : Tape) (s : Ledger) (live : List Nat)
    (a r : Nat) (port : Port) (q : Packet u) :
    (dispatchWith f t s live a r port q).tag = (dispatchWith g t s live a r port q).tag ∧
    ((dispatchWith f t s live a r port q).tag ≠ .share →
      dispatchWith f t s live a r port q = dispatchWith g t s live a r port q) := by
  cases port <;> simp only [dispatchWith] <;> (repeat' split) <;> simp

-- Success in the one-more experiment: every challenger logarithm is
-- output after fewer logarithm calls than challenger points.
def oneMoreWin (x : Path u) : Prop :=
  recovered x ∧ (replay x).count.x.delivered < u.d
end Audit.Finite

namespace Audit.Finite.Instance
open Audit.Concrete Audit.Exact Adaptive Domain
open scoped Classical
noncomputable section
variable (g : Group) (u : Budget) {A : Type} (pol : A → Policy u) (fuel time : A → Nat)
  (output : ∀ a, 1 ≤ time a)

-- The win event of the direct experiment, on the world the real side uses.
def plainWin (keys : List Address) (a : A) (p : World × World) : Prop :=
  let v := (source g u pol fuel time output keys).trial a
    (chooseReal (source g u pol fuel time output keys).ok p)
  (Plain.play v.t (scalarShare v.secret) v.policy v.fuel {}).2.win = true

-- The reduction inequality stated for the direct experiment.
theorem plainSecurity (B M : Nat) (big : 2^512 ≤ B) (add : ∀ P Q, g.add P Q < B)
    (within : ∀ a w, accepted ((source g u pol fuel time output (smallKeys B M u.N)).trial a w).path)
    (a : A) (bd : Bounded u pol B M a) (ds : Distinct u pol a)
    (adm : ∀ w, Sampled g u (smallKeys B M u.N) w →
      Rows.Sessions.Admissible (run g u pol fuel time a w)) :
    let G := (source g u pol fuel time output (smallKeys B M u.N)).game
      (law g u pol fuel time output (smallKeys B M u.N) within)
    G.family.shift (G.family.probability (plainWin g u pol fuel time output (smallKeys B M u.N) a)) ≤
      G.family.probability (fun w => recovered (G.run a w)) := by
  have e : plainWin g u pol fuel time output (smallKeys B M u.N) a =
      ((source g u pol fuel time output (smallKeys B M u.N)).game
        (law g u pol fuel time output (smallKeys B M u.N) within)).family.realWin a := by
    funext p
    exact propext (by
      show _ = true ↔ _ = true
      rw [← (Plain.realPlain _).2.1]
      exact Iff.rfl)
  rw [e]
  exact boundedSecurity g u pol fuel time output B M big add within a bd ds adm

#print axioms plainSecurity

-- The same inequality with success in the one-more experiment on the right.
theorem oneMoreSecurity (B M : Nat) (big : 2^512 ≤ B) (add : ∀ P Q, g.add P Q < B)
    (within : ∀ a w, accepted ((source g u pol fuel time output (smallKeys B M u.N)).trial a w).path)
    (a : A) (bd : Bounded u pol B M a) (ds : Distinct u pol a)
    (adm : ∀ w, Sampled g u (smallKeys B M u.N) w →
      Rows.Sessions.Admissible (run g u pol fuel time a w)) :
    let G := (source g u pol fuel time output (smallKeys B M u.N)).game
      (law g u pol fuel time output (smallKeys B M u.N) within)
    G.family.shift (G.family.probability (plainWin g u pol fuel time output (smallKeys B M u.N) a)) ≤
      G.family.probability (fun w => oneMoreWin (G.run a w)) := by
  have e : (fun w => oneMoreWin (((source g u pol fuel time output (smallKeys B M u.N)).game
        (law g u pol fuel time output (smallKeys B M u.N) within)).run a w)) =
      (fun w => recovered (((source g u pol fuel time output (smallKeys B M u.N)).game
        (law g u pol fuel time output (smallKeys B M u.N) within)).run a w)) := by
    funext w
    exact propext ⟨fun h => h.1,fun h => ⟨h,(logCalls _ (within a w.2)).2⟩⟩
  intro G
  show G.family.shift _ ≤ G.family.probability (fun w => oneMoreWin (G.run a w))
  rw [show (fun w => oneMoreWin (G.run a w)) = (fun w => recovered (G.run a w)) from e]
  exact plainSecurity g u pol fuel time output B M big add within a bd ds adm

#print axioms oneMoreSecurity

end
end Audit.Finite.Instance
