import PriorOwner
namespace Audit.Finite.Rows.RosterProof
open Audit.Concrete RosterLog Sessions
variable {u : Budget}
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

theorem coordSum (t : Tape) (cs : List Column) (j : Nat) :
    (cs.foldl (fun v a => mix t v a.vec a.raw) (fun _ => 0)) j =
      sum t.n (fun a => a.vec j) cs := by
  unfold sum
  suffices aux : ∀ v : Vec, (cs.foldl (fun v a => mix t v a.vec a.raw) v) j =
      cs.foldl (fun b a => (b+a.raw*a.vec j)%t.n) (v j) by exact aux _
  induction cs with
  | nil => exact fun _ => rfl
  | cons a cs ih =>
    intro v; rw [List.foldl_cons,List.foldl_cons,ih]; rfl

theorem rosterActive (x : Path u) (ar : Arithmetic x.tape)
    (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (clean : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j)
    (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (l : Challenge.Registered) (mem : l ∈ (Challenge.before x xs i).1.lists)
    (j : Nat) (lj : j < u.s) (active : Challenge.inK l (2*j+2))
    (nz : ∃ v ∈ l.points, v (2*j+2)%x.tape.n ≠ 0) :
    l.l.v (2*j+2)%x.tape.n ≠ 0 := by
  obtain ⟨pre,post,k,part',running,init,ro,pts⟩ := registration x xs ys i part live l mem
  let st := process x.tape pre
  let cs := columns x.tape k.arg.ps
  have elig := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp init).1).2
  have miss := (Bool.and_eq_true_iff.mp init).2
  have free : unseen x.tape k.arg.ps (book x.tape pre) :=
    Classical.byContradiction (fun bad => digest (screened x pre post k part' running init bad))
  have inside : memberK cs (2*j+2) := by
    simpa [Challenge.inK,pts,List.any_map,Function.comp_def,memberK,cs] using active
  rw [pts] at nz
  obtain ⟨v,hv,h⟩ := nz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  have ne : sum x.tape.n (fun a => a.vec (2*j+2)) cs ≠ 0 := by
    apply nonzero x.tape ar cs (indexND _ _) (fixed _ _) _ ⟨a,ha,h⟩
    intro z target hit
    apply clean
    apply detected x pre post k part' running init free z _ hit
    apply Target.slot j lj
    unfold first; dsimp only; unfold cs at inside
    rw [if_pos inside]
    exact target
  rw [ro,rosterVector x.tape st.db k.arg.ps miss elig,coordSum]
  have red : sum x.tape.n (fun a => a.vec (2*j+2)) cs % x.tape.n =
      sum x.tape.n (fun a => a.vec (2*j+2)) cs := by
    obtain ⟨zs,e⟩ : ∃ zs, cs = zs.reverse := ⟨cs.reverse,by simp⟩
    rw [e]; cases zs <;> simp [sum,List.foldl_append]
  exact fun eq => ne (red.symm.trans eq)

theorem unassigned (x : Path u) (ok : accepted x) (one : 1 < x.tape.n)
    (j : Nat) (lj : j < u.s) (none : ∀ i < count x, slot x i ≠ j) :
    terminalCoeff x ok one (2*j+2) (by omega) (by unfold Budget.d; omega) =
      terminal x (2*j+2)%x.tape.n := by
  have zero (k) (hk : k < count x) : mat x (k+1) (2*j+2) = 0 := by
    have h := (annotation x.tape (selected x)).2
    have ne := none k hk
    unfold slot at ne
    have eq := h.even (k+1) (by omega) hk (j+1) (by omega) lj
    rw [Nat.mul_add,Nat.mul_one] at eq
    exact eq.trans (if_neg (by omega))
  let p := replayPorts x ok
  suffices aux : ∀ k (le : k ≤ count x),
      (p.residue one (2*j+2) (by omega) (by unfold Budget.d; omega) k le).val
        (terminal x) = terminal x (2*j+2)%x.tape.n by exact aux _ (Nat.le_refl _)
  intro k; induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    simp only [Ports.residue,Form.plus,Form.times,Form.coord,ih (by omega)]
    have z : (replay x).db.F (k+1) (2*j+2) = 0 := zero k hk
    simp [z]

theorem support (x : Path u) (ok : accepted x) (ar : Arithmetic x.tape)
    (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (clean : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j)
    (ch : ¬ ∃ j, matchesAt (2^256) (Challenge.log x) j)
    (short : Short x) (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (fresh : (Challenge.before x xs i).2 = true)
    (p : Challenge.Cut) (ep : p = (Challenge.before x xs i).1)
    (l : Challenge.Registered) (known : Challenge.known p p.key.2.1 = some l)
    (agree : Agrees x p l)
    (j : Nat) (lj : j < u.s) (anchor : Anchor p l (2*j+2))
    (zero : terminalCoeff x ok ar.one (2*j+2) (by omega) (by unfold Budget.d; omega) = 0) :
    ∃ k < count x, slot x k = j := by
  apply Classical.byContradiction
  intro no
  have absent (k) (hk : k < count x) : slot x k ≠ j := fun e => no ⟨k,hk,e⟩
  rw [unassigned x ok ar.one j lj absent,agree _ (by omega) (by unfold Budget.d; omega)] at zero
  subst p
  obtain ⟨m,inv⟩ := cutOps x xs i
  have mem := List.mem_of_find?_eq_some known
  unfold Anchor at anchor
  split at anchor
  · rename_i inside
    rw [m] at anchor
    have slope := rosterActive x ar digest clean xs ys i part live l mem j lj inside anchor
    apply ch
    apply Challenge.detected x xs ys i part live fresh
    apply Challenge.Target.zero l j known lj
    unfold Challenge.zeroTest; dsimp only
    rw [if_pos inside]
    exact affineRoot ar _ m inv _ _ _ (short _) slope zero
  · rename_i off
    obtain ⟨pre,post,k,_,_,init,ro,pts⟩ := registration x xs ys i part live l mem
    have out : memberK (columns x.tape k.arg.ps) (2*j+2) = false := by
      simpa [Challenge.inK,pts,List.any_map,Function.comp_def,memberK] using off
    have elig := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp init).1).2
    have miss := (Bool.and_eq_true_iff.mp init).2
    rw [ro,rosterVector _ _ _ miss elig,outside _ _ _ out,Nat.zero_mul,Nat.add_zero] at zero
    rw [m] at anchor
    exact anchor zero

#print axioms support
end Audit.Finite.Rows.RosterProof
