import PriorCut
namespace Audit.Finite.Rows.Sessions
open Audit.Concrete RosterProof RosterLog
variable {u : Budget}
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

theorem subZero (n a b : Nat) (pos : 0 < n) (z : Challenge.sub n a b%n = 0) : a%n = b%n := by
  have h := subRestore n a b pos
  rw [← Nat.mod_add_mod,z,Nat.zero_add] at h
  exact h.symm

-- With a binding from the history at the cut, the slope comparison of
-- the challenge log forces both slope differences to vanish.
theorem cutSlope (x : Path u) (ar : Arithmetic x.tape)
    (ch : ¬ ∃ j, matchesAt (2^256) (Challenge.log x) j)
    (short : Short x) (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (fresh : (Challenge.before x xs i).2 = true)
    (p : Challenge.Cut) (ep : p = (Challenge.before x xs i).1)
    (l : Challenge.Registered) (known : Challenge.known p p.key.2.1 = some l)
    (agree : Agrees x p l) (j : Nat) (lj : j < u.s)
    (b : Nat) (hb : b ∈ Challenge.residues p)
    (se : b*terminal x (2*j+2)%x.tape.n = terminal x (2*j+3)%x.tape.n) :
    Challenge.sub x.tape.n (l.l.v (2*j+3)) (b*l.l.v (2*j+2))%x.tape.n = 0 ∧
    Challenge.sub x.tape.n (p.nonce (2*j+3)) (b*p.nonce (2*j+2))%x.tape.n = 0 := by
  have pos := Nat.lt_trans Nat.zero_lt_one ar.one
  have hN := subRestore x.tape.n (p.nonce (2*j+3)) (b*p.nonce (2*j+2)) pos
  have hL := subRestore x.tape.n (l.l.v (2*j+3)) (b*l.l.v (2*j+2)) pos
  have ev := evaluate (x.tape.challenge p.key%2^256) hN hL
  have y : (b*p.nonce (2*j+2) + b*l.l.v (2*j+2)*(x.tape.challenge p.key%2^256))%x.tape.n =
      (p.nonce (2*j+3) + l.l.v (2*j+3)*(x.tape.challenge p.key%2^256))%x.tape.n := by
    rw [Nat.mul_assoc,← Nat.mul_add,← Nat.mul_mod_mod,
      ← agree _ (by omega) (by unfold Budget.d; omega),Nat.mul_mod_mod,se,
      agree _ (by omega) (by unfold Budget.d; omega)]
  have key := cancel x.tape.n _ 0 _ pos
    ((ev.trans y.symm).trans (congrArg (· % x.tape.n) (Nat.zero_add _).symm))
  rw [Nat.zero_mod] at key
  by_cases hB : Challenge.sub x.tape.n (l.l.v (2*j+3)) (b*l.l.v (2*j+2))%x.tape.n = 0
  · refine ⟨hB,?_⟩
    rw [← Nat.add_mod_mod,← Nat.mod_mul_mod,hB,Nat.zero_mul,Nat.zero_mod,Nat.add_zero] at key
    exact key
  · apply False.elim
    subst p
    obtain ⟨m,inv⟩ := cutOps x xs i
    apply ch
    apply Challenge.detected x xs ys i part live fresh
    apply Challenge.Target.slope l b j known hb lj
    unfold Challenge.slopeTest; dsimp only
    rw [m]
    exact affineRoot ar _ m inv _ _ _ (short _) hB key

theorem mixSub (t : Tape) (pos : 0 < t.n) (b c c' : Nat) (V A : Vec) (m : Nat) :
    Challenge.sub t.n (mix t V A m c') (b*mix t V A m c)%t.n =
      (Challenge.sub t.n (V c') (b*V c) + Challenge.sub t.n (A c') (b*A c)*m)%t.n := by
  have e : (b*mix t V A m c)%t.n = (b*V c + b*A c*m)%t.n := by
    simp only [mix,Nat.mul_mod_mod,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm m (A c)]
  have eq := subMix t.n (V c') (A c') (b*V c) (b*A c) m pos
  rw [← eq]
  unfold Challenge.sub
  rw [e,Nat.mod_mod,Nat.mod_mod]
  simp only [mix,Nat.mul_comm m]

theorem weightedSub (t : Tape) (pos : 0 < t.n) (b c c' : Nat) (cs : List Column) :
    Challenge.sub t.n ((cs.foldl (fun v a => mix t v a.vec a.raw) (fun _ => 0)) c')
      (b*(cs.foldl (fun v a => mix t v a.vec a.raw) (fun _ => 0)) c)%t.n =
      RosterProof.sum t.n (fun a => Challenge.sub t.n (a.vec c') (b*a.vec c)) cs := by
  obtain ⟨xs,rfl⟩ : ∃ xs, cs = xs.reverse := ⟨cs.reverse,by simp⟩
  induction xs with
  | nil => simp [Challenge.sub,RosterProof.sum]
  | cons a xs ih =>
    unfold RosterProof.sum at *
    rw [List.reverse_cons,List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.foldl_cons,List.foldl_nil,mixSub t pos,← Nat.mod_add_mod,ih,Nat.mul_comm _ a.raw]

-- A binding that preceded the registration is a frozen slope of the
-- roster log. A zero aggregate difference then holds point by point.
theorem pointSlopes (x : Path u) (ar : Arithmetic x.tape)
    (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (clean : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j)
    (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (l : Challenge.Registered) (mem : l ∈ (Challenge.before x xs i).1.lists)
    (j : Nat) (lj : j < u.s) (inside : Challenge.inK l (2*j+2))
    (w : Challenge.Prior) (early : BeforeList x l w)
    (agg : Challenge.sub x.tape.n (l.l.v (2*j+3)) (w.b*l.l.v (2*j+2))%x.tape.n = 0) :
    ∀ v ∈ l.points, Challenge.sub x.tape.n (v (2*j+3)) (w.b*v (2*j+2))%x.tape.n = 0 := by
  have pos := Nat.lt_trans Nat.zero_lt_one ar.one
  obtain ⟨pre,post,k,part',running,init,ro,pts⟩ := registration x xs ys i part live l mem
  let st := process x.tape pre
  let cs := columns x.tape k.arg.ps
  have elig := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp init).1).2
  have miss := (Bool.and_eq_true_iff.mp init).2
  have free : unseen x.tape k.arg.ps (book x.tape pre) :=
    Classical.byContradiction (fun bad => digest (screened x pre post k part' running init bad))
  have hw := early pre post k part' running ⟨init,ro,pts⟩
  have ins : memberK cs (2*j+2) := by
    simpa [Challenge.inK,pts,List.any_map,Function.comp_def,memberK,cs] using inside
  apply Classical.byContradiction
  intro no
  have slope : ∃ c ∈ cs, Challenge.sub x.tape.n (c.vec (2*j+3)) (w.b*c.vec (2*j+2))%x.tape.n ≠ 0 := by
    apply Classical.byContradiction
    intro none
    apply no
    intro v hv
    rw [pts] at hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact Classical.byContradiction (fun nz => none ⟨a,ha,nz⟩)
  apply nonzero x.tape ar cs (indexND _ _) (fixed _ _)
    (fun a => Challenge.sub x.tape.n (a.vec (2*j+3)) (w.b*a.vec (2*j+2))) slope
  · intro z target hit
    apply clean
    apply detected x pre post k part' running init free z _ hit
    apply Target.slope w j _ lj
    · unfold second; dsimp only
      rw [if_pos ins]
      exact target
    · change w ∈ (RosterLog.replayBook x.tape pre {} {}).hist.prior
      rw [historyEq]; exact hw
  · rw [← weightedSub x.tape pos,← rosterVector x.tape st.db k.arg.ps miss elig,← ro]
    exact agg

-- Proportional coordinates follow once the second coordinate is reduced.
theorem proportional (x : Path u) (ar : Arithmetic x.tape)
    (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (clean : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j)
    (ch : ¬ ∃ j, matchesAt (2^256) (Challenge.log x) j)
    (short : Short x) (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (fresh : (Challenge.before x xs i).2 = true)
    (p : Challenge.Cut) (ep : p = (Challenge.before x xs i).1)
    (l : Challenge.Registered) (known : Challenge.known p p.key.2.1 = some l)
    (agree : Agrees x p l) (j : Nat) (lj : j < u.s)
    (w : Challenge.Prior) (hw : w ∈ p.prior)
    (se : w.b*terminal x (2*j+2)%x.tape.n = terminal x (2*j+3)%x.tape.n)
    (canon : if Challenge.inK l (2*j+2) then ∀ v ∈ l.points, v (2*j+3) < p.n
      else p.nonce (2*j+3) < p.n)
    (early : Challenge.inK l (2*j+2) → BeforeList x l w) :
    (if Challenge.inK l (2*j+2) then l.points.all (fun v => v (2*j+3) == w.b*v (2*j+2)%p.n)
     else p.nonce (2*j+3) == w.b*p.nonce (2*j+2)%p.n) = true := by
  have pos := Nat.lt_trans Nat.zero_lt_one ar.one
  obtain ⟨agg,non⟩ := cutSlope x ar ch short xs ys i part live fresh p ep l known agree j lj w.b
    (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨w,hw,rfl⟩))) se
  have m : p.n = x.tape.n := by rw [ep]; exact (cutOps x xs i).1
  rw [m] at canon ⊢
  split
  · rename_i inside
    rw [if_pos inside] at canon
    have mem : l ∈ (Challenge.before x xs i).1.lists := by
      rw [← ep]; exact List.mem_of_find?_eq_some known
    have all := pointSlopes x ar digest clean xs ys i part live l mem j lj inside w (early inside) agg
    apply List.all_eq_true.mpr
    intro v hv
    have e := subZero _ _ _ pos (all v hv)
    rw [Nat.mod_eq_of_lt (canon v hv)] at e
    exact beq_iff_eq.mpr e
  · rename_i off
    rw [if_neg off] at canon
    have e := subZero _ _ _ pos non
    rw [Nat.mod_eq_of_lt canon] at e
    exact beq_iff_eq.mpr e

#print axioms proportional
end Audit.Finite.Rows.Sessions
