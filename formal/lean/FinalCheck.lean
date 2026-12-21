import ScanPivot
import ChallengeLog

namespace Audit.Finite.Rows
open Audit.Concrete
variable {u : Budget}
set_option exponentiation.threshold 600

-- Convert a zero affine value into the actual target of the final
-- challenge comparison. Equality of raw challenges needs c < n.
theorem affineRoot {t : Tape} (ar : Arithmetic t) (p : Challenge.Cut)
    (modulus : p.n = t.n) (inverse : p.inv = t.inv)
    (a b c : Nat) (short : c < t.n) (slope : b%t.n ≠ 0)
    (hit : (a+b*c)%t.n = 0) : Challenge.root p a b = some c := by
  have pos := Nat.lt_trans Nat.zero_lt_one ar.one
  have neg : Challenge.sub t.n 0 a = b*c%t.n := by
    have lt := Nat.mod_lt a pos
    have z : (Challenge.sub t.n 0 a + a)%t.n = 0 := by
      unfold Challenge.sub
      rw [Nat.zero_add,Nat.mod_add_mod,← Nat.add_mod_mod,Nat.sub_add_cancel (by omega),Nat.mod_self]
    rw [Nat.add_comm] at hit
    have e := cancel _ _ _ _ pos (z.trans hit.symm)
    unfold Challenge.sub at *
    rwa [Nat.mod_mod] at e
  unfold Challenge.root
  rw [modulus,inverse,if_neg slope,neg,Nat.mod_mul_mod,Nat.mul_comm b c,
    Nat.mul_assoc,← Nat.mul_mod_mod c,← Nat.mod_mul_mod b,
    ar.inv _ (Nat.mod_lt b pos) slope,Nat.mul_one,Nat.mod_eq_of_lt short]

def terminalCoeff (x : Path u) (ok : accepted x) (one : 1 < x.tape.n)
    (c : Nat) (pc : 0 < c) (lc : c ≤ u.d) :=
  let r := (replay x).count.x.delivered
  ((replayPorts x ok).residue one c pc lc r (Nat.le_refl _)).val ((replay x).db.F (r+1))

-- The first coordinate is the only one that needs the final affine
-- check. Any nonzero nonce coordinate already proves independence.
def Coverage (x : Path u) (ok : accepted x) (one : 1 < x.tape.n) :=
  (∀ c (pc : 0 < c) (lc : c ≤ u.d), 1 < c →
        terminalCoeff x ok one c pc lc = 0) →
      ∃ (xs ys : List (Input u)) (i : Input u) (l : Challenge.Registered) (a b : Nat),
        let cut := Challenge.before x xs i
        let p := cut.1
        let c := x.tape.challenge p.key % 2^256
        selected x = xs ++ i::ys ∧ (process x.tape xs).count.x.out = 0 ∧ cut.2 = true ∧
        Challenge.known p p.key.2.1 = some l ∧ Challenge.coefficients p l u.s = some (a,b) ∧
        b%x.tape.n ≠ 0 ∧
        terminalCoeff x ok one 1 (by decide) (by unfold Budget.d; omega) =
          (a+b*c)%x.tape.n

structure Checked (x : Path u) (ok : accepted x) : Prop where
  field : Field x.tape u.d
  original : System x.tape u.d ((replay x).count.x.delivered+1) (replay x).db.F
  cover : Coverage x ok field.one

theorem cutOps (x : Path u) (xs : List (Input u)) (i : Input u) :
    let p := (Challenge.before x xs i).1
    p.n = x.tape.n ∧ p.inv = x.tape.inv := by
  simp only [Challenge.before,Challenge.schedule,Challenge.prepare]
  split <;> exact ⟨rfl,rfl⟩

def Short (x : Path u) :=
  ∀ key, x.tape.challenge key % 2^256 < x.tape.n

theorem shortGame {A W : Type} (g : Games A W) (a : A) (w : W) :
    Short (g.run a w) := by
  intro key
  rw [g.order]
  have span := g.span
  have h := Nat.mod_lt ((g.run a w).tape.challenge key) (by decide : 0 < 2^256)
  omega

theorem fromFinal (x : Path u) (ok : accepted x) (ar : Arithmetic x.tape)
    (short : Short x)
    (clean : ¬ ∃ j, matchesAt (2^256) (Challenge.log x) j)
    (cover : Coverage x ok ar.one) :
    Nonzero x ok ar.one := by
  apply Classical.byContradiction
  intro no
  have z (c) (pc : 0 < c) (lc : c ≤ u.d) : terminalCoeff x ok ar.one c pc lc = 0 :=
    Classical.byContradiction (fun nz => no ⟨c,pc,lc,nz⟩)
  obtain ⟨xs,ys,i,l,a,b,part,live,fresh,known,coef,slope,eq⟩ :=
    cover (fun c pc lc _ => z c pc lc)
  apply clean
  apply Challenge.detected x xs ys i part live fresh
  apply Challenge.Target.final l known
  unfold Challenge.finalRoot
  rw [coef]
  obtain ⟨m,inv⟩ := cutOps x xs i
  exact affineRoot ar _ m inv a b _ (short _) slope (eq.symm.trans (z _ _ _))

theorem checkedCertificate (x : Path u) {ok : accepted x}
    (short : Short x)
    (clean : ¬ ∃ j, matchesAt (2^256) (Challenge.log x) j)
    (h : Checked x ok) : Extracts x :=
  certificate x (ok := ok) ⟨h.field,h.original,
    fromFinal x ok ⟨h.field.one,h.field.inv⟩ short clean h.cover⟩

#print axioms fromFinal
#print axioms checkedCertificate
end Audit.Finite.Rows
