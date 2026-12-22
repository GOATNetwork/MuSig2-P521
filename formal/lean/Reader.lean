import Lazy
import Plain
namespace Audit.Finite.Adaptive
open Audit.Concrete
variable {K : Type} {R S : Type}

-- A program that reads table entries one at a time. Each address and
-- the result depend only on the answers received so far.
inductive Prog (K R : Type) where
  | ret (r : R) : Prog K R
  | read (k : K) (next : Nat → Prog K R) : Prog K R

namespace Prog
def eval : Prog K R → Table K → R
  | .ret r, _ => r
  | .read k f, t => (f (t k)).eval t

def bind : Prog K R → (R → Prog K S) → Prog K S
  | .ret r, g => g r
  | .read k f, g => .read k (fun v => (f v).bind g)

theorem evalBind (p : Prog K R) (g : R → Prog K S) (t : Table K) :
    (p.bind g).eval t = (g (p.eval t)).eval t := by
  induction p with
  | ret r => rfl
  | read k f ih => exact ih (t k)

def walk : Prog K R → List (K × Nat) → Option K
  | .ret _, _ => none
  | .read k _, [] => some k
  | .read _ f, (_,v)::h => walk (f v) h

-- The reader of a program: the next address from the answers so far.
def reader (p : Prog K R) : Policy K := fun h => walk p h.reverse

def finish : Prog K R → List (K × Nat) → Option R
  | .ret r, [] => some r
  | .ret _, _::_ => none
  | .read _ _, [] => none
  | .read _ f, (_,v)::h => finish (f v) h

inductive Depth : Prog K R → Nat → Prop where
  | ret (r : R) (n : Nat) : Depth (.ret r) n
  | read {k : K} {f : Nat → Prog K R} {n : Nat} : (∀ v, Depth (f v) n) → Depth (.read k f) (n+1)

theorem Depth.mono {p : Prog K R} {a b : Nat} (d : Depth p a) (le : a ≤ b) : Depth p b := by
  induction d generalizing b with
  | ret r n => exact .ret r b
  | read _ ih =>
    obtain ⟨c,rfl⟩ : ∃ c, b = c+1 := ⟨b-1,by omega⟩
    exact .read (fun v => ih v (by omega))

theorem Depth.bind {p : Prog K R} {g : R → Prog K S} {a b : Nat} (d : Depth p a)
    (e : ∀ r, Depth (g r) b) : Depth (p.bind g) (a+b) := by
  induction d with
  | ret r n => exact (e r).mono (Nat.le_add_left _ _)
  | read _ ih =>
    rw [Nat.add_right_comm]
    exact .read ih

theorem runRet (r : R) (t : Table K) (fuel : Nat) : run (reader (.ret r : Prog K R)) t fuel = [] := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simp only [run,ih]; rfl

theorem runRead (k : K) (f : Nat → Prog K R) (t : Table K) (fuel : Nat) :
    run (reader (.read k f)) t (fuel+1) = run (reader (f (t k))) t fuel ++ [(k,t k)] := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    have a : reader (.read k f) (run (reader (.read k f)) t (fuel+1)) =
        reader (f (t k)) (run (reader (f (t k))) t fuel) := by
      rw [ih]
      simp only [reader,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append,walk]
    rw [run,a,ih]
    simp only [run]
    cases reader (f (t k)) (run (reader (f (t k))) t fuel) <;> rfl

-- After as many reads as the depth, the transcript determines the result.
theorem transcript {p : Prog K R} {n : Nat} (d : Depth p n) (t : Table K) :
    finish p (run (reader p) t n).reverse = some (p.eval t) := by
  induction d with
  | ret r n => rw [runRet]; rfl
  | @read k f n _ ih =>
    rw [runRead]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,finish,eval]
    exact ih (t k)

def fold {X A : Type} (f : A → X → Prog K A) : List X → A → Prog K A
  | [], a => .ret a
  | x::xs, a => (f a x).bind (fold f xs)

theorem evalFold {X A : Type} (f : A → X → Prog K A) (g : A → X → A) (t : Table K)
    (h : ∀ a x, (f a x).eval t = g a x) (xs : List X) (a : A) :
    (fold f xs a).eval t = xs.foldl g a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [fold,evalBind,h,ih,List.foldl_cons]

theorem depthFold {X A : Type} (f : A → X → Prog K A) (h : ∀ a x, Depth (f a x) 1)
    (xs : List X) (a : A) : Depth (fold f xs a) xs.length := by
  induction xs generalizing a with
  | nil => exact .ret a _
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_comm]
    exact (h a x).bind ih
end Prog
#print axioms Prog.transcript
end Audit.Finite.Adaptive

namespace Audit.Finite.Plain
open Audit.Concrete Adaptive
variable {u : Budget}

-- The experiment of Plain.lean as a program reading the four tables.
-- `b` supplies the group and the challenger points only.
def stepM (b : Tape) (h : Nat) (a : Nat × Nat) (x : Nat × Nat) : Prog Address (Nat × Nat) :=
  if x.2 = 1 then .ret (b.add a.1 (b.mul 1 x.1),if x.1 == b.Y 1 then 1 else a.2)
  else .read (.weight h x.1) fun w =>
    .ret (b.add a.1 (b.mul (w % b.n) x.1),if x.1 == b.Y 1 then w % b.n else a.2)

def aggregateM (b : Tape) (key : List Nat) : Prog Address (Nat × Nat) :=
  if key.contains (b.Y 1) then
    .read (.digest key) fun h => Prog.fold (stepM b h) key.zipIdx (0,0)
  else .ret (0,0)

def recordM (b : Tape) (U V Q : Nat) (m : Msg) : Prog Address Record :=
  .read (.binding (U,V,Q,m)) fun r =>
    .read (.challenge (b.add U (b.mul (r % b.n) V),Q,m)) fun c =>
      .ret ⟨b.add U (b.mul (r % b.n) V),r % b.n,c⟩

def resultM (share : Nat → Nat → Nat → Nat) (b : Tape) (sent : LKey → Msg → Bool)
    (live : List Nat) (a : Nat) (port : Port) (q : Packet u) :
    Prog Address (Tag × Answer × (LKey → Msg → Bool)) :=
  let key := names q.ps
  match port with
  | .start => .ret (.start,.pair (a+1) (b.Y (2*a+2)) (b.Y (2*a+3)),sent)
  | .list => .read (.digest key) fun d => .ret (.hashL,.word d,sent)
  | .weight => .read (.weight q.k q.Q) fun w => .ret (.hashW,.word w,sent)
  | .bind => .read (.binding (q.U.x,q.V.x,q.Q,q.m)) fun r => .ret (.hashB,.word r,sent)
  | .chal => .read (.challenge (q.U.x,q.Q,q.m)) fun c => .ret (.hashC,.word c,sent)
  | .finish =>
    if q.k ∉ live then .ret (.dead,.error,sent) else
    (aggregateM b key).bind fun g =>
    if !eligible b q.ps || g.1 == 0 || q.U.x == 0 || q.V.x == 0 then .ret (.before,.error,sent) else
    (recordM b q.U.x q.V.x g.1 q.m).bind fun z =>
    if z.R = 0 then .ret (.after,.error,sent) else
    .ret (.share,.word (share (2*q.k) z.b ((g.2*z.c)%b.n)),put sent key (put (sent key) q.m true))
  | .output =>
    (aggregateM b key).bind fun g =>
    if !eligible b q.ps || g.1 == 0 || q.U.x == 0 || sent key q.m then .ret (.outEarly,.lose,sent) else
    .read (.challenge (q.U.x,g.1,q.m)) fun c =>
    if b.mul q.sig b.G != b.add q.U.x (b.mul c g.1) then .ret (.outFail,.lose,sent)
    else .ret (.outWin,.win,sent)

def respondM (b : Tape) (share : Nat → Nat → Nat → Nat) (p : State) (i : Input u) :
    Prog Address State :=
  if p.out = 0 then (resultM share b p.sent p.live p.starts i.port i.arg).bind
    fun z => .ret (next p i.arg.k z) else .ret p

def playM (b : Tape) (share : Nat → Nat → Nat → Nat) (ask : Policy u) :
    Nat → State → Prog Address (List (Input u) × State)
  | 0, p => .ret ([],p)
  | fuel+1, p =>
    if p.out = 0 then
      match ask (b.Y 1) p.answers with
      | none => .ret ([],p)
      | some i => (respondM b share p i).bind fun p' =>
          (playM b share ask fuel p').bind fun z => .ret (i::z.1,z.2)
    else .ret ([],p)

theorem evalStep (b : Tape) (f : Table Address) (h : Nat) (a x : Nat × Nat) :
    (stepM b h a x).eval f = step (withOracles b f) h a x := by
  unfold stepM step
  split <;> rename_i c <;> simp [Prog.eval,c,withOracles]

theorem evalAggregate (b : Tape) (f : Table Address) (key : List Nat) :
    (aggregateM b key).eval f = aggregate (withOracles b f) key := by
  unfold aggregateM aggregate
  show (if key.contains (b.Y 1) then _ else _ : Prog Address (Nat × Nat)).eval f =
    if key.contains (b.Y 1) then _ else _
  split
  · exact Prog.evalFold _ _ f (evalStep b f _) _ _
  · rfl

theorem evalRecord (b : Tape) (f : Table Address) (U V Q : Nat) (m : Msg) :
    (recordM b U V Q m).eval f = record (withOracles b f) U V Q m := rfl

theorem evalResult (share : Nat → Nat → Nat → Nat) (b : Tape) (f : Table Address)
    (sent : LKey → Msg → Bool) (live : List Nat) (a : Nat) (port : Port) (q : Packet u) :
    (resultM share b sent live a port q).eval f =
      result share (withOracles b f) sent live a port q := by
  have el : eligible (withOracles b f) q.ps = eligible b q.ps := rfl
  cases port
  case finish =>
    simp only [resultM,result,el]
    split
    · rfl
    · simp only [Prog.evalBind,evalAggregate]
      split
      · rfl
      · simp only [Prog.evalBind,evalRecord]
        split <;> rfl
  case output =>
    simp only [resultM,result,el,Prog.evalBind,evalAggregate]
    split
    · rfl
    · simp only [Prog.eval]
      split <;> rename_i c
      · exact (if_pos c).symm
      · exact (if_neg c).symm
  all_goals rfl

theorem evalRespond (b : Tape) (f : Table Address) (share : Nat → Nat → Nat → Nat)
    (p : State) (i : Input u) :
    (respondM b share p i).eval f = respond (withOracles b f) share p i := by
  unfold respondM respond
  split
  · simp only [Prog.evalBind,evalResult]; rfl
  · rfl

theorem evalPlay (b : Tape) (f : Table Address) (share : Nat → Nat → Nat → Nat)
    (ask : Policy u) (n : Nat) (p : State) :
    (playM b share ask n p).eval f = play (withOracles b f) share ask n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [playM,play]
    show (if p.out = 0 then (match ask (b.Y 1) p.answers with
        | none => (.ret ([],p) : Prog Address (List (Input u) × State))
        | some i => _) else _).eval f =
      if p.out = 0 then (match ask (b.Y 1) p.answers with
        | none => ([],p)
        | some i => _) else _
    split
    · cases ask (b.Y 1) p.answers with
      | none => rfl
      | some i => simp only [Prog.evalBind,evalRespond,ih]; rfl
    · rfl

theorem depthAggregate (b : Tape) (key : List Nat) :
    Prog.Depth (aggregateM b key) (key.length+1) := by
  unfold aggregateM
  split
  · refine .read (fun h => ?_)
    have d := Prog.depthFold (stepM b h) (fun a x => by
      unfold stepM; split
      · exact .ret _ _
      · exact .read (fun _ => .ret _ _)) key.zipIdx (0,0)
    rwa [List.length_zipIdx] at d
  · exact .ret _ _

theorem depthResult (share : Nat → Nat → Nat → Nat) (b : Tape) (sent : LKey → Msg → Bool)
    (live : List Nat) (a : Nat) (port : Port) (q : Packet u) :
    Prog.Depth (resultM share b sent live a port q) (u.N+3) := by
  have len : (names q.ps).length + 1 ≤ u.N+1 := by
    simp only [names,List.length_map]; exact Nat.succ_le_succ q.size
  have ag := (depthAggregate b (names q.ps)).mono len
  have one (k : Address) (g : Nat → Tag × Answer × (LKey → Msg → Bool)) :
      Prog.Depth (.read k fun v => .ret (g v)) (u.N+3) :=
    (Prog.Depth.read (n:=0) (fun _ => .ret _ _)).mono (by omega)
  cases port
  case start => exact .ret _ _
  case list => exact one _ _
  case weight => exact one _ _
  case bind => exact one _ _
  case chal => exact one _ _
  case finish =>
    simp only [resultM]
    split
    · exact .ret _ _
    · refine ag.bind (b:=2) (fun g => ?_)
      split
      · exact .ret _ _
      · have rec : Prog.Depth (recordM b q.U.x q.V.x g.1 q.m) 2 :=
          .read (fun _ => .read (fun _ => .ret _ _))
        refine (rec.bind (b:=0) (fun z => ?_))
        split <;> exact .ret _ _
  case output =>
    simp only [resultM]
    refine ag.bind (b:=2) (fun g => ?_)
    split
    · exact .ret _ _
    · refine (Prog.Depth.read (n:=0) (fun c => ?_)).mono (by omega)
      split <;> exact .ret _ _

theorem depthPlay (b : Tape) (share : Nat → Nat → Nat → Nat) (ask : Policy u) (n : Nat)
    (p : State) : Prog.Depth (playM b share ask n p) (n*(u.N+3)) := by
  induction n generalizing p with
  | zero => exact .ret _ _
  | succ n ih =>
    simp only [playM]
    split
    · cases ask (b.Y 1) p.answers with
      | none => exact .ret _ _
      | some i =>
        have r : Prog.Depth (respondM b share p i) (u.N+3) := by
          unfold respondM
          by_cases c : p.out = 0
          · rw [if_pos c]
            exact ((depthResult share b p.sent p.live p.starts i.port i.arg).bind (b:=0)
              (fun _ => .ret _ _))
          · rw [if_neg c]
            exact .ret _ _
        rw [Nat.succ_mul,Nat.add_comm]
        exact r.bind (fun p' => (ih p').bind (b:=0) (fun _ => .ret _ _))
    · exact .ret _ _

-- The experiment under tables fixed in advance is the experiment that
-- draws each fresh table entry on demand. Its run is a function of the
-- transcript of its reads, and each transcript has the probability that
-- sampling on demand gives it.
theorem onDemand (b : Tape) (share : Nat → Nat → Nat → Nat) (ask : Policy u) (n : Nat)
    (ks : List Address) (f : Table Address) (mf : f ∈ tables alphabet ks) :
    let p := playM b share ask n {}
    let h := run p.reader f (n*(u.N+3))
    p.finish h.reverse = some (play (withOracles b f) share ask n {}) ∧
    Lazy alphabet ks p.reader (n*(u.N+3)) h ∧
    mass (tables alphabet ks) (fun f' => run p.reader f' (n*(u.N+3)) = h) * Adaptive.price alphabet ks h =
      (tables alphabet ks).length := by
  refine ⟨?_,eagerLazy _ _ _ f mf _,lazyLaw _ _ _ f mf _⟩
  rw [Prog.transcript (depthPlay b share ask n {}) f,evalPlay]

#print axioms onDemand
end Audit.Finite.Plain

namespace Audit.Finite.Instance
open Audit.Concrete Audit.Exact Adaptive Domain
open scoped Classical
noncomputable section
variable (g : Group) (u : Budget) {A : Type} (pol : A → Policy u) (fuel time : A → Nat)
  (output : ∀ a, 1 ≤ time a)

-- The same for the experiment on a world of the instance. The program
-- is built from the challenger points alone, not from the table.
theorem worldOnDemand (keys : List Address) (a : A) (y : List Nat) (f : Table Address)
    (mf : f ∈ tables alphabet (domain keys)) :
    let v := (source g u pol fuel time output keys).trial a (y,f)
    let v0 := (source g u pol fuel time output keys).trial a (y,fun _ => 0)
    let p := Plain.playM (baseTape g y) (scalarShare v0.secret) (pol a) (fuel a) {}
    let h := Adaptive.run p.reader f (fuel a*(u.N+3))
    p.finish h.reverse = some (Plain.play v.t (scalarShare v.secret) v.policy v.fuel {}) ∧
    Lazy alphabet (domain keys) p.reader (fuel a*(u.N+3)) h ∧
    mass (tables alphabet (domain keys)) (fun f' => Adaptive.run p.reader f' (fuel a*(u.N+3)) = h) *
      Adaptive.price alphabet (domain keys) h = (tables alphabet (domain keys)).length :=
  Plain.onDemand (baseTape g y) _ (pol a) (fuel a) (domain keys) f mf

#print axioms worldOnDemand
end
end Audit.Finite.Instance
