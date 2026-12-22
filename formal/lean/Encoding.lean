import Adaptive
namespace Audit.Finite.Encoding
open Audit.Concrete Adaptive

-- The wire encoding of the four hash inputs. A byte is a number, `be w`
-- is the big-endian encoding on w bytes, and `frame` prefixes a field
-- with its length on eight bytes. A point field is the 66-byte encoding
-- of the word that names the point.
def be : Nat → Nat → List Nat
  | 0, _ => []
  | w+1, n => be w (n/256) ++ [n % 256]

def frame (v : List Nat) : List Nat := be 8 v.length ++ v

theorem beLength (w n : Nat) : (be w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [be,ih]

theorem beByte (w n : Nat) : ∀ b ∈ be w n, b < 256 := by
  induction w generalizing n with
  | zero => intro b m; cases m
  | succ w ih =>
    intro b m
    rcases List.mem_append.mp m with m|m
    · exact ih _ b m
    · rw [List.mem_singleton.mp m]; exact Nat.mod_lt _ (by decide)

theorem beInj (w : Nat) : ∀ n n', n < 256^w → n' < 256^w → be w n = be w n' → n = n' := by
  induction w with
  | zero => intro n n' h h' _; simp at h h'; omega
  | succ w ih =>
    intro n n' h h' e
    obtain ⟨a,b⟩ := List.append_inj' e rfl
    have q := ih (n/256) (n'/256)
      (by rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at h; exact h)
      (by rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at h'; exact h') a
    have r : n % 256 = n' % 256 := List.cons.inj b |>.1
    have := Nat.div_add_mod n 256
    have := Nat.div_add_mod n' 256
    omega

theorem frameInj (v v' r r' : List Nat) (hv : v.length < 256^8) (hv' : v'.length < 256^8)
    (e : frame v ++ r = frame v' ++ r') : v = v' ∧ r = r' := by
  unfold frame at e
  rw [List.append_assoc,List.append_assoc] at e
  obtain ⟨a,b⟩ := List.append_inj e (by rw [beLength,beLength])
  exact List.append_inj b (beInj 8 _ _ hv hv' a)

def pack (key : List Nat) : List Nat := key.flatMap (be 66)

theorem packLength (key : List Nat) : (pack key).length = key.length*66 := by
  induction key with
  | nil => rfl
  | cons x xs ih => simp only [pack,List.flatMap_cons,List.length_append,beLength,List.length_cons] at ih ⊢; omega

theorem packInj : ∀ key key' : List Nat, (∀ x ∈ key, x < 256^66) → (∀ x ∈ key', x < 256^66) →
    pack key = pack key' → key = key' := by
  intro key
  induction key with
  | nil =>
    intro key' _ _ e
    cases key' with
    | nil => rfl
    | cons y ys =>
      have := congrArg List.length e
      rw [packLength,packLength] at this
      simp only [List.length_cons,List.length_nil] at this
      omega
  | cons x xs ih =>
    intro key' h h' e
    cases key' with
    | nil =>
      have := congrArg List.length e
      rw [packLength,packLength] at this
      simp only [List.length_cons,List.length_nil] at this
      omega
    | cons y ys =>
      simp only [pack,List.flatMap_cons] at e
      obtain ⟨a,b⟩ := List.append_inj e (by rw [beLength,beLength])
      rw [beInj 66 x y (h x (by simp)) (h' y (by simp)) a,
        ih ys (fun z m => h z (by simp [m])) (fun z m => h' z (by simp [m])) b]

-- The domain prefix and the four domain tags are fixed by the
-- specification. Only their distinctness and length are used.
structure Tags where
  pre : List Nat
  L : List Nat
  W : List Nat
  B : List Nat
  C : List Nat
  short : L.length < 256^8 ∧ W.length < 256^8 ∧ B.length < 256^8 ∧ C.length < 256^8
  distinct : L ≠ W ∧ L ≠ B ∧ L ≠ C ∧ W ≠ B ∧ W ≠ C ∧ B ≠ C

def encode (g : Tags) : Address → List Nat
  | .digest key => g.pre ++ (frame g.L ++ (be 8 64 ++ (frame (pack key) ++ [])))
  | .weight d P => g.pre ++ (frame g.W ++ (be 8 66 ++ (frame (be 64 d) ++ (frame (be 66 P) ++ []))))
  | .binding (U,V,Q,m) => g.pre ++ (frame g.B ++ (be 8 66 ++
      (frame (be 66 U) ++ (frame (be 66 V) ++ (frame (be 66 Q) ++ (frame m ++ []))))))
  | .challenge (R,Q,m) => g.pre ++ (frame g.C ++ (be 8 32 ++
      (frame (be 66 R) ++ (frame (be 66 Q) ++ (frame m ++ [])))))
  | .reserve _ => []

-- The typed addresses that have an encoding: points and digests of the
-- stated widths, lists and messages whose byte length fits eight bytes.
def Fits : Address → Prop
  | .digest key => (∀ x ∈ key, x < 256^66) ∧ key.length*66 < 256^8
  | .weight d P => d < 256^64 ∧ P < 256^66
  | .binding (U,V,Q,m) => U < 256^66 ∧ V < 256^66 ∧ Q < 256^66 ∧ m.length < 256^8
  | .challenge (R,Q,m) => R < 256^66 ∧ Q < 256^66 ∧ m.length < 256^8
  | .reserve _ => False

-- Each encoded string names exactly one typed address.
theorem encodeInj (g : Tags) (a a' : Address) (h : Fits a) (h' : Fits a')
    (e : encode g a = encode g a') : a = a' := by
  have s66 (n : Nat) : (be 66 n).length < 256^8 := by rw [beLength]; decide
  have s64 (n : Nat) : (be 64 n).length < 256^8 := by rw [beLength]; decide
  obtain ⟨sL,sW,sB,sC⟩ := g.short
  obtain ⟨d1,d2,d3,d4,d5,d6⟩ := g.distinct
  cases a with
  | reserve _ => exact h.elim
  | digest key =>
    cases a' with
    | reserve _ => exact h'.elim
    | digest key' =>
      have t := (frameInj _ _ _ _ sL sL (List.append_cancel_left e)).2
      have f := (frameInj _ _ _ _ (by rw [packLength]; exact h.2) (by rw [packLength]; exact h'.2)
        (List.append_cancel_left t)).1
      rw [packInj key key' h.1 h'.1 f]
    | weight d P => exact absurd (frameInj _ _ _ _ sL sW (List.append_cancel_left e)).1 d1
    | binding k => obtain ⟨U,V,Q,m⟩ := k; exact absurd (frameInj _ _ _ _ sL sB (List.append_cancel_left e)).1 d2
    | challenge k => obtain ⟨R,Q,m⟩ := k; exact absurd (frameInj _ _ _ _ sL sC (List.append_cancel_left e)).1 d3
  | weight d P =>
    cases a' with
    | reserve _ => exact h'.elim
    | digest key' => exact absurd (frameInj _ _ _ _ sW sL (List.append_cancel_left e)).1 (Ne.symm d1)
    | weight d' P' =>
      have t := (frameInj _ _ _ _ sW sW (List.append_cancel_left e)).2
      obtain ⟨f1,t1⟩ := frameInj _ _ _ _ (s64 _) (s64 _) (List.append_cancel_left t)
      obtain ⟨f2,_⟩ := frameInj _ _ _ _ (s66 _) (s66 _) t1
      rw [beInj 64 d d' h.1 h'.1 f1,beInj 66 P P' h.2 h'.2 f2]
    | binding k => obtain ⟨U,V,Q,m⟩ := k; exact absurd (frameInj _ _ _ _ sW sB (List.append_cancel_left e)).1 d4
    | challenge k => obtain ⟨R,Q,m⟩ := k; exact absurd (frameInj _ _ _ _ sW sC (List.append_cancel_left e)).1 d5
  | binding k =>
    obtain ⟨U,V,Q,m⟩ := k
    cases a' with
    | reserve _ => exact h'.elim
    | digest key' => exact absurd (frameInj _ _ _ _ sB sL (List.append_cancel_left e)).1 (Ne.symm d2)
    | weight d' P' => exact absurd (frameInj _ _ _ _ sB sW (List.append_cancel_left e)).1 (Ne.symm d4)
    | binding k' =>
      obtain ⟨U',V',Q',m'⟩ := k'
      have t := (frameInj _ _ _ _ sB sB (List.append_cancel_left e)).2
      obtain ⟨f1,t1⟩ := frameInj _ _ _ _ (s66 _) (s66 _) (List.append_cancel_left t)
      obtain ⟨f2,t2⟩ := frameInj _ _ _ _ (s66 _) (s66 _) t1
      obtain ⟨f3,t3⟩ := frameInj _ _ _ _ (s66 _) (s66 _) t2
      obtain ⟨f4,_⟩ := frameInj _ _ _ _ h.2.2.2 h'.2.2.2 t3
      rw [beInj 66 U U' h.1 h'.1 f1,beInj 66 V V' h.2.1 h'.2.1 f2,
        beInj 66 Q Q' h.2.2.1 h'.2.2.1 f3,f4]
    | challenge k' => obtain ⟨R,Q',m'⟩ := k'; exact absurd (frameInj _ _ _ _ sB sC (List.append_cancel_left e)).1 d6
  | challenge k =>
    obtain ⟨R,Q,m⟩ := k
    cases a' with
    | reserve _ => exact h'.elim
    | digest key' => exact absurd (frameInj _ _ _ _ sC sL (List.append_cancel_left e)).1 (Ne.symm d3)
    | weight d' P' => exact absurd (frameInj _ _ _ _ sC sW (List.append_cancel_left e)).1 (Ne.symm d5)
    | binding k' => obtain ⟨U',V',Q',m'⟩ := k'; exact absurd (frameInj _ _ _ _ sC sB (List.append_cancel_left e)).1 (Ne.symm d6)
    | challenge k' =>
      obtain ⟨R',Q',m'⟩ := k'
      have t := (frameInj _ _ _ _ sC sC (List.append_cancel_left e)).2
      obtain ⟨f1,t1⟩ := frameInj _ _ _ _ (s66 _) (s66 _) (List.append_cancel_left t)
      obtain ⟨f2,t2⟩ := frameInj _ _ _ _ (s66 _) (s66 _) t1
      obtain ⟨f3,_⟩ := frameInj _ _ _ _ h.2.2 h'.2.2 t2
      rw [beInj 66 R R' h.1 h'.1 f1,beInj 66 Q Q' h.2.1 h'.2.1 f2,f3]

set_option exponentiation.threshold 600 in
-- The compact point encoding BE66(x + 2^527 (y mod 2)) determines the
-- coordinate and the parity.
theorem compactInj (x x' b b' : Nat) (hx : x < 2^527) (hx' : x' < 2^527) (hb : b < 2)
    (hb' : b' < 2) (e : be 66 (x+2^527*b) = be 66 (x'+2^527*b')) : x = x' ∧ b = b' := by
  have w : (256:Nat)^66 = 2*2^527 := by decide
  generalize (2:Nat)^527 = M at *
  have q := beInj 66 _ _ (by rw [w]; cases b with | zero => omega | succ b => cases b with | zero => omega | succ b => omega)
    (by rw [w]; cases b' with | zero => omega | succ b => cases b with | zero => omega | succ b => omega) e
  cases b with
  | zero => cases b' with
    | zero => omega
    | succ b' => cases b' with | zero => omega | succ c => omega
  | succ b => cases b with
    | zero => cases b' with
      | zero => omega
      | succ b' => cases b' with | zero => omega | succ c => omega
    | succ c => omega

#print axioms compactInj
#print axioms encodeInj
end Audit.Finite.Encoding
