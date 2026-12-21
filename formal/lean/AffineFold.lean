import PriorUnique
import SessionSum
namespace Audit.Finite.Rows.Sessions
open Audit.Concrete
variable {u : Budget}
set_option maxHeartbeats 2000000

-- The correction for session j is determined by the actual matrix.
-- A relevant session needs a matching earlier record. Uniqueness
-- and success of the search are derived, not fields of this witness.
def MatchAt (x : Path u) (p : Challenge.Cut) (l : Challenge.Registered) (j : Nat) :=
  let i := 2*j+2
  (Challenge.inK l i = false → l.l.v i % p.n = 0) ∧
  ((Challenge.inK l i = true ∨ p.nonce i ≠ 0) →
    Anchor p l i ∧ ∃ w ∈ p.prior, Challenge.qualify p l i w ∧
      ∃ owner, Challenge.known p w.key.2.1 = some owner ∧
        owner.l.alpha*w.c%p.n = weight x j%p.n)

theorem termAt (x : Path u) (p : Challenge.Cut) (l : Challenge.Registered)
    (ar : Arithmetic x.tape) (modulus : p.n = x.tape.n)
    (nd : DistinctPrior p) (j : Nat) (matchAt : MatchAt x p l j) :
    ∃ a b, Challenge.term p l j = some (a,b) ∧
      a%p.n = weight x j * p.nonce (2*j+2)%p.n ∧
      b%p.n = weight x j * l.l.v (2*j+2)%p.n := by
  let i := 2*j+2
  have out (h : Challenge.inK l i = false) : weight x j*l.l.v i%p.n = 0 := by
    rw [← Nat.mul_mod_mod,matchAt.1 h,Nat.mul_zero,Nat.zero_mod]
  by_cases use : Challenge.inK l i = true ∨ p.nonce i ≠ 0
  · obtain ⟨anchor,w,mem,yes,owner,known,eq⟩ := matchAt.2 use
    have unique := singlePrior ar p modulus nd l i anchor w mem yes
    refine ⟨owner.l.alpha*w.c*p.nonce i,
      if Challenge.inK l i then owner.l.alpha*w.c*l.l.v i else 0,?_,mulCong _ _ _ _ eq,?_⟩
    · have no : (!Challenge.inK l i && p.nonce i == 0) = false := by
        rcases use with h|h <;> simp [h]
      unfold Challenge.term
      simp only [i] at no unique
      simp [no,unique,known,i]
    · split
      · exact mulCong _ _ _ _ eq
      · rename_i e; exact (Nat.zero_mod _).trans (out (by simpa using e)).symm
  · have e : Challenge.inK l i = false := by cases h : Challenge.inK l i <;> simp_all
    have z : p.nonce i = 0 := Classical.byContradiction (fun h => use (.inr h))
    refine ⟨0,0,?_,?_,(Nat.zero_mod _).trans (out e).symm⟩
    · simp only [i] at e z
      simp [Challenge.term,e,z]
    · simp only [i] at z
      simp [z]

theorem subRestore (n a b : Nat) (pos : 0 < n) :
    (Challenge.sub n a b+b)%n = a%n := by
  have := Nat.mod_lt b pos
  unfold Challenge.sub
  rw [Nat.mod_add_mod,← Nat.add_mod_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right]

theorem restoreSum {n a b c d : Nat} (pos : 0 < n) (eq : b%n = d%n) :
    (Challenge.sub n a b + (c+d))%n = (a+c)%n := by
  rw [Nat.add_comm c d,← Nat.add_assoc]
  exact addCong _ _ _ _ _ ((addCong _ _ _ _ _ rfl eq.symm).trans (subRestore _ _ _ pos)) rfl

def correction (x : Path u) (V : Vec) (j : Nat) := weight x j * V (2*j+2)

theorem fold (x : Path u) (p : Challenge.Cut) (l : Challenge.Registered)
    (ar : Arithmetic x.tape) (modulus : p.n = x.tape.n)
    (nd : DistinctPrior p) (s : Nat) (each : ∀ j < s, MatchAt x p l j) :
    ∃ a b, Challenge.coefficients p l s = some (a,b) ∧
      (a + total (correction x p.nonce) s)%p.n = p.nonce 1%p.n ∧
      (b + total (correction x l.l.v) s)%p.n = l.l.v 1%p.n := by
  induction s with
  | zero => exact ⟨_,_,rfl,by simp [total],by simp [total]⟩
  | succ s ih =>
    obtain ⟨a,b,prev,ea,eb⟩ := ih (fun j hj => each j (by omega))
    obtain ⟨v,w,hit,ev,ew⟩ := termAt x p l ar modulus nd s (each s (by omega))
    have pos : 0 < p.n := by rw [modulus]; exact Nat.lt_trans Nat.zero_lt_one ar.one
    refine ⟨Challenge.sub p.n a v,Challenge.sub p.n b w,?_,?_,?_⟩
    · unfold Challenge.coefficients at *
      rw [List.range_succ,List.foldlM_append,prev]
      simp [hit]
    · rw [total]; exact (restoreSum pos ev).trans ea
    · rw [total]; exact (restoreSum pos ew).trans eb

theorem evaluate {n a b v w x y : Nat} (c : Nat)
    (h : (a+v)%n = x%n) (g : (b+w)%n = y%n) :
    ((a+b*c)+(v+w*c))%n = (x+y*c)%n := by
  rw [Nat.add_add_add_comm,← Nat.add_mul]
  exact addCong _ _ _ _ _ h (mulCong _ _ _ _ g)

theorem evalTotal (x : Path u) (n c : Nat) (V W T : Vec)
    (e : ∀ i, 0 < i → i ≤ u.d → T i%n = (V i + W i*c)%n)
    (k : Nat) (hk : k ≤ u.s) :
    (total (correction x V) k + total (correction x W) k*c)%n =
      total (correction x T) k%n := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have h := e (2*k+2) (by omega) (by unfold Budget.d; omega)
    rw [total,total,total,Nat.add_mul,Nat.add_add_add_comm]
    apply addCong _ _ _ _ _ (ih (by omega))
    unfold correction
    rw [Nat.mul_assoc,← Nat.mul_add,Nat.mul_comm (weight x k),Nat.mul_comm (weight x k)]
    exact mulCong _ _ _ _ h.symm

def Agrees (x : Path u) (p : Challenge.Cut) (l : Challenge.Registered) :=
  ∀ i, 0 < i → i ≤ u.d → terminal x i%x.tape.n =
    (p.nonce i + l.l.v i*(x.tape.challenge p.key%2^256))%x.tape.n

def KeyGuard (x : Path u) (l : Challenge.Registered) :=
  l.l.v 1%x.tape.n ≠ total (correction x l.l.v) u.s%x.tape.n

theorem affine (x : Path u) (ok : accepted x) (p : Challenge.Cut)
    (l : Challenge.Registered) (ar : Arithmetic x.tape) (modulus : p.n = x.tape.n)
    (nd : DistinctPrior p) (each : ∀ j < u.s, MatchAt x p l j)
    (agree : Agrees x p l) (guard : KeyGuard x l) :
    ∃ a b, Challenge.coefficients p l u.s = some (a,b) ∧ b%x.tape.n ≠ 0 ∧
      ((replayPorts x ok).residue ar.one 1 (by decide) (by unfold Budget.d; omega)
        (count x) (Nat.le_refl _)).val (terminal x) =
      (a+b*(x.tape.challenge p.key%2^256))%x.tape.n := by
  obtain ⟨a,b,coef,ea,eb⟩ := fold x p l ar modulus nd u.s each
  rw [modulus] at ea eb
  refine ⟨a,b,coef,?_,?_⟩
  · intro e
    rw [← Nat.mod_add_mod,e,Nat.zero_add] at eb
    exact guard eb.symm
  let c := x.tape.challenge p.key%2^256
  have ev := evaluate c ea eb
  have sums := evalTotal x x.tape.n c p.nonce l.l.v (terminal x) agree u.s (Nat.le_refl _)
  have h := addCong _ (a+b*c) (a+b*c) _ _ rfl sums
  have eq := h.symm.trans (ev.trans (agree 1 (by decide) (by unfold Budget.d; omega)).symm)
  have actual := residueSum x ok ar.one (terminal x) (count x) (Nat.le_refl _)
  unfold correction at eq
  rw [reindex x ok (terminal x)] at eq
  have result := cancel _ _ _ _ (Nat.lt_trans Nat.zero_lt_one ar.one) (actual.trans eq.symm)
  rw [Nat.mod_eq_of_lt (Form.small _ _)] at result
  exact result

#print axioms affine
end Audit.Finite.Rows.Sessions
