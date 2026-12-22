import Proth
namespace Audit.Finite.Proth

-- Modular exponentiation by squaring, on the bits of the exponent.
def mpow (b N : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % N
  | f+1, e =>
    let h := mpow b N f (e/2)
    if e % 2 = 1 then h*h%N*b%N else h*h%N

theorem mpowEq (b N : Nat) : ∀ f e, e < 2^f → mpow b N f e = b^e % N := by
  intro f
  induction f with
  | zero =>
    intro e h
    have : e = 0 := by simp at h; omega
    subst this; rfl
  | succ f ih =>
    intro e h
    have half : e/2 < 2^f := by rw [Nat.pow_succ] at h; omega
    simp only [mpow,ih _ half]
    by_cases odd : e % 2 = 1
    · rw [if_pos odd]
      obtain ⟨k,rfl⟩ : ∃ k, e = 2*k+1 := ⟨e/2,by omega⟩
      have hk : (2*k+1)/2 = k := by omega
      rw [hk,← Nat.mul_mod,Nat.mod_mul_mod,Nat.pow_succ,Nat.two_mul,Nat.pow_add]
    · rw [if_neg odd]
      obtain ⟨k,rfl⟩ : ∃ k, e = 2*k := ⟨e/2,by omega⟩
      have hk : (2*k)/2 = k := by omega
      rw [hk,← Nat.mul_mod,Nat.two_mul,Nat.pow_add]

def prod : List Nat → Nat
  | [] => 1
  | q::l => q * prod l

-- A proper divisor of a product of primes divides the product with one
-- of them removed.
theorem proper : ∀ (L : List Nat), (∀ r ∈ L, Prime r) → ∀ h, h ∣ prod L → h ≠ prod L →
    ∃ r U, r ∈ L ∧ prod L = r*U ∧ h ∣ U := by
  intro L
  induction L with
  | nil =>
    intro _ h dv ne
    exact absurd (Nat.dvd_one.mp dv) ne
  | cons q L ih =>
    intro hp h dv ne
    have pq := hp q (by simp)
    rcases pq.2 _ (Nat.gcd_dvd_right h q) with g | g
    · refine ⟨q,prod L,by simp,rfl,?_⟩
      have a : h ∣ Nat.gcd (h * prod L) (q * prod L) :=
        Nat.dvd_gcd (Nat.dvd_mul_right _ _) dv
      rwa [Nat.gcd_mul_right,g,Nat.one_mul] at a
    · obtain ⟨h',eh⟩ : q ∣ h := g ▸ Nat.gcd_dvd_left h q
      have q0 : 0 < q := by have := pq.1; omega
      have dv' : h' ∣ prod L := by
        rw [eh] at dv
        exact Nat.dvd_of_mul_dvd_mul_left q0 dv
      have ne' : h' ≠ prod L := by
        intro c; exact ne (by rw [eh,c]; rfl)
      obtain ⟨r,U,mr,eU,hU⟩ := ih (fun r m => hp r (by simp [m])) h' dv' ne'
      refine ⟨r,q*U,by simp [mr],?_,?_⟩
      · show q * prod L = r*(q*U)
        rw [eU,Nat.mul_left_comm]
      · rw [eh]; exact Nat.mul_dvd_mul_left q hU

-- Every divisor other than one of N is at least F, given an element b
-- whose order modulo each such divisor is F, a product of primes.
theorem big (N F b q : Nat) (L : List Nat) (hp : ∀ r ∈ L, Prime r) (hF : F = prod L)
    (N1 : 1 < N) (full : b^F % N = 1)
    (tests : ∀ r U, r ∈ L → F = r*U → Nat.gcd (b^U % N + N - 1) N = 1)
    (dv : q ∣ N) (ne : q ≠ 1) : F ≤ q := by
  have q0 : q ≠ 0 := by
    intro h; rw [h] at dv; have := Nat.eq_zero_of_zero_dvd dv; omega
  have q1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  have fullq : b^F % q = 1 % q := by
    rw [← Nat.mod_mod_of_dvd _ dv,full]
  apply pigeon q F (fun i => b^i % q)
  · intro i _
    exact Nat.mod_lt _ (by omega)
  · have key : ∀ i j, i < j → j < F → b^i % q = b^j % q → False := by
      intro i j lt hj e
      have d1 : b^(j-i) % q = 1 % q := by
        have a : b^F * b^(j-i) = b^(F-i) * b^j := by
          rw [← Nat.pow_add,← Nat.pow_add]; congr 1; omega
        have c : b^(F-i) * b^i = b^F := by
          rw [← Nat.pow_add]; congr 1; omega
        calc b^(j-i) % q = (b^F * b^(j-i)) % q := by
              rw [Nat.mul_mod,fullq,← Nat.mul_mod,Nat.one_mul]
          _ = (b^(F-i) * b^j) % q := by rw [a]
          _ = (b^(F-i) * b^i) % q := by rw [Nat.mul_mod,← e,← Nat.mul_mod]
          _ = 1 % q := by rw [c,fullq]
      have g1 := gcdOne b q (j-i) F d1 fullq
      have gl : Nat.gcd (j-i) F < F :=
        Nat.lt_of_le_of_lt (Nat.gcd_le_left _ (by omega)) (by omega)
      have dvF : Nat.gcd (j-i) F ∣ prod L := by rw [← hF]; exact Nat.gcd_dvd_right _ _
      have neF : Nat.gcd (j-i) F ≠ prod L := by rw [← hF]; exact Nat.ne_of_lt gl
      obtain ⟨r,U,mr,eU,k,hk⟩ := proper L hp _ dvF neF
      have one : b^U % q = 1 % q := by
        rw [hk,Nat.pow_mul,powMod,g1,← powMod,onePow]
      have t := tests r U mr (hF.trans eU)
      have x1 : (b^U % N) % q = 1 := by rw [Nat.mod_mod_of_dvd _ dv,one,q1]
      have xpos : 1 ≤ b^U % N := by
        apply Nat.pos_of_ne_zero
        intro z; rw [z,Nat.zero_mod] at x1; omega
      have dq : q ∣ b^U % N + N - 1 := by
        have s : b^U % N + N - 1 = (b^U % N - 1) + N := by omega
        rw [s]
        refine Nat.dvd_add ?_ dv
        refine ⟨b^U % N / q,?_⟩
        have := Nat.div_add_mod (b^U % N) q
        omega
      have := Nat.dvd_gcd dq dv
      rw [t] at this
      exact ne (Nat.dvd_one.mp this)
    intro i j hi hj e
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (key i j h hj e).elim
    · exact h
    · exact (key j i h hi e.symm).elim

-- Pocklington's criterion in the form used below: N - 1 need not be
-- named. An element of order F modulo every divisor, with N < F^2.
theorem pocklington (N F b fuel : Nat) (L : List Nat) (hp : ∀ r ∈ L, Prime r)
    (hF : F = prod L) (N1 : 1 < N) (sq : N < F*F) (fl : F < 2^fuel)
    (full : mpow b N fuel F = 1)
    (tests : ∀ r ∈ L, Nat.gcd (mpow b N fuel (F/r) + N - 1) N = 1) : Prime N := by
  have full' : b^F % N = 1 := by rw [← mpowEq b N fuel F fl]; exact full
  have tests' : ∀ r U, r ∈ L → F = r*U → Nat.gcd (b^U % N + N - 1) N = 1 := by
    intro r U mr e
    have r0 : 0 < r := by have := (hp r mr).1; omega
    have eU : F / r = U := by rw [e]; exact Nat.mul_div_cancel_left U r0
    have F0 : 0 < F := by
      apply Nat.pos_of_ne_zero; intro z; rw [z] at sq; omega
    have lt : U < 2^fuel := by
      refine Nat.lt_of_le_of_lt ?_ fl
      rw [e]; exact Nat.le_mul_of_pos_left U r0
    rw [← mpowEq b N fuel U lt,← eU]
    exact tests r mr
  refine ⟨N1,?_⟩
  intro d hd
  by_cases d1 : d = 1
  · exact .inl d1
  · right
    obtain ⟨e,he⟩ := hd
    by_cases e1 : e = 1
    · rw [e1,Nat.mul_one] at he; exact he.symm
    · exfalso
      have ld := big N F b d L hp hF N1 full' tests' ⟨e,he⟩ d1
      have le := big N F b e L hp hF N1 full' tests' ⟨d,by rw [he,Nat.mul_comm]⟩ e1
      have := Nat.mul_le_mul ld le
      rw [← he] at this
      omega

-- Trial division, for the small primes at the bottom of a chain.
theorem small (n : Nat) (h1 : 1 < n) (h : ∀ d, d < n → 2 ≤ d → n % d ≠ 0) : Prime n := by
  refine ⟨h1,?_⟩
  intro d hd
  have le : d ≤ n := Nat.le_of_dvd (by omega) hd
  by_cases e : d = n
  · exact .inr e
  · left
    have d0 : d ≠ 0 := by
      intro z; rw [z] at hd; have := Nat.eq_zero_of_zero_dvd hd; omega
    apply Classical.byContradiction
    intro d1
    exact h d (by omega) (by omega) (Nat.mod_eq_zero_of_dvd hd)

theorem allNil : ∀ r ∈ ([] : List Nat), Prime r := fun _ m => by cases m

theorem allCons {a : Nat} {l : List Nat} (h : Prime a) (t : ∀ r ∈ l, Prime r) :
    ∀ r ∈ a::l, Prime r := by
  intro r m
  rcases List.mem_cons.mp m with rfl | m
  · exact h
  · exact t r m

#print axioms pocklington
end Audit.Finite.Proth
