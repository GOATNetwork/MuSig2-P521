namespace Audit.Finite.Proth

-- An injective map from n numbers into m numbers has n at most m.
theorem pigeon : ∀ (m n : Nat) (f : Nat → Nat), (∀ i, i < n → f i < m) →
    (∀ i j, i < n → j < n → f i = f j → i = j) → n ≤ m := by
  intro m
  induction m with
  | zero =>
    intro n f b _
    cases n with
    | zero => exact Nat.le_refl _
    | succ n => exact absurd (b 0 (Nat.succ_pos _)) (Nat.not_lt_zero _)
  | succ m ih =>
    intro n f b inj
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      apply Nat.succ_le_succ
      apply ih n (fun i => if f i = m then f n else f i)
      · intro i hi
        have bi := b i (by omega)
        have bn := b n (by omega)
        show (if f i = m then f n else f i) < m
        split
        · rename_i e
          have : f n ≠ m := fun h => by
            have := inj i n (by omega) (by omega) (e.trans h.symm)
            omega
          omega
        · omega
      · intro i j hi hj e
        split at e <;> split at e
        · rename_i a c; exact inj i j (by omega) (by omega) (a.trans c.symm)
        · have := inj n j (by omega) (by omega) e; omega
        · have := inj i n (by omega) (by omega) e; omega
        · exact inj i j (by omega) (by omega) e

theorem powMod (a b n : Nat) : a^b % n = (a % n)^b % n := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_mod,ih,Nat.mul_mod ((a%n)^b) (a%n),Nat.mod_mod]

theorem onePow (b : Nat) : 1^b = 1 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.pow_succ,ih]

-- Exponents that give one modulo q are closed under the gcd.
theorem gcdOne (c q : Nat) (x y : Nat) (hx : c^x % q = 1 % q) (hy : c^y % q = 1 % q) :
    c^(Nat.gcd x y) % q = 1 % q := by
  induction x, y using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left]; exact hy
  | H1 m n pos ih =>
    rw [Nat.gcd_rec]
    apply ih _ hx
    have e : c^n = (c^m)^(n/m) * c^(n%m) := by
      rw [← Nat.pow_mul,← Nat.pow_add,Nat.div_add_mod]
    have one : (c^m)^(n/m) % q = 1 % q := by rw [powMod,hx,← powMod,onePow]
    rw [e,Nat.mul_mod,one,← Nat.mul_mod,Nat.one_mul] at hy
    exact hy

theorem oddDvd (g x : Nat) (odd : g % 2 = 1) (h : g ∣ 2*x) : g ∣ x := by
  obtain ⟨s,hs⟩ := h
  have ev : s % 2 = 0 := by
    have := congrArg (· % 2) hs
    simp only [Nat.mul_mod_right,Nat.mul_mod,odd,Nat.one_mul,Nat.mod_mod] at this
    omega
  exact ⟨s/2,by
    have : s = 2*(s/2) := by omega
    rw [this,← Nat.mul_assoc,Nat.mul_comm g 2,Nat.mul_assoc] at hs
    omega⟩

-- A proper divisor of a power of two divides the next lower power.
theorem lower : ∀ (m g : Nat), g ∣ 2^m → g < 2^m → g ∣ 2^(m-1) := by
  intro m
  induction m with
  | zero =>
    intro g h lt
    have := Nat.eq_one_of_dvd_one h
    simp at lt; omega
  | succ m ih =>
    intro g h lt
    rw [Nat.pow_succ,Nat.mul_comm] at h lt
    show g ∣ 2^m
    rcases Nat.mod_two_eq_zero_or_one g with ev | odd
    · obtain ⟨k,hk⟩ : ∃ k, g = 2*k := ⟨g/2,by omega⟩
      subst hk
      have hk : k ∣ 2^m := by
        obtain ⟨s,hs⟩ := h
        exact ⟨s,by rw [Nat.mul_assoc] at hs; omega⟩
      have kl : k < 2^m := by omega
      have low := ih k hk kl
      cases m with
      | zero => simp at kl; subst kl; simp at hk
      | succ m =>
        have low' : k ∣ 2^m := low
        rw [Nat.pow_succ,Nat.mul_comm (2^m) 2]
        exact Nat.mul_dvd_mul (Nat.dvd_refl 2) low'
    · exact oddDvd g _ odd h

def Prime (n : Nat) := 1 < n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

theorem sqPred (q : Nat) (h : 2 ≤ q) : (q-1)*(q-1) % q = 1 % q := by
  obtain ⟨r,rfl⟩ : ∃ r, q = r+2 := ⟨q-2,by omega⟩
  have e : (r+2-1)*(r+2-1) = (r+2)*r+1 := by
    have : r+2-1 = r+1 := by omega
    rw [this,Nat.add_mul,Nat.mul_add,Nat.add_mul]
    omega
  rw [e,Nat.mul_add_mod]

-- Every divisor other than one of N = k 2^m + 1 is at least 2^m, given
-- a witness c of order 2^m.
theorem large (k m c q N : Nat) (pos : 1 ≤ m) (hN : N = k*2^m+1)
    (wit : c^(2^(m-1)) % N = N-1) (dv : q ∣ N) (ne : q ≠ 1) : 2^m ≤ q := by
  have two : 2^m = 2^(m-1)*2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have odd : N % 2 = 1 := by
    rw [hN,two,← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_add_mod]
  obtain ⟨t,ht⟩ := dv
  have q0 : q ≠ 0 := by
    intro h; rw [h,Nat.zero_mul] at ht; omega
  have q2 : q ≠ 2 := by
    intro h; rw [h] at ht; rw [ht,Nat.mul_mod_right] at odd; omega
  have t0 : t ≠ 0 := by
    intro h; rw [h,Nat.mul_zero] at ht; omega
  have half : c^(2^(m-1)) % q = q-1 := by
    rw [← Nat.mod_mod_of_dvd _ ⟨t,ht⟩,wit]
    obtain ⟨t',rfl⟩ : ∃ t', t = t'+1 := ⟨t-1,by omega⟩
    have : N-1 = q*t'+(q-1) := by rw [ht,Nat.mul_succ]; omega
    rw [this,Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have q1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  have full : c^(2^m) % q = 1 % q := by
    rw [two,Nat.pow_mul,powMod,half,Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    exact sqPred q (by omega)
  apply pigeon q (2^m) (fun i => c^i % q)
  · intro i _
    exact Nat.mod_lt _ (by omega)
  · have key : ∀ i j, i < j → j < 2^m → c^i % q = c^j % q → False := by
      intro i j lt hj e
      have d1 : c^(j-i) % q = 1 % q := by
        have a : c^(2^m) * c^(j-i) = c^(2^m-i) * c^j := by
          rw [← Nat.pow_add,← Nat.pow_add]; congr 1; omega
        have b : c^(2^m-i) * c^i = c^(2^m) := by
          rw [← Nat.pow_add]; congr 1; omega
        calc c^(j-i) % q = (c^(2^m) * c^(j-i)) % q := by
              rw [Nat.mul_mod,full,← Nat.mul_mod,Nat.one_mul]
          _ = (c^(2^m-i) * c^j) % q := by rw [a]
          _ = (c^(2^m-i) * c^i) % q := by rw [Nat.mul_mod,← e,← Nat.mul_mod]
          _ = 1 % q := by rw [b,full]
      have g1 := gcdOne c q (j-i) (2^m) d1 full
      have gl : Nat.gcd (j-i) (2^m) < 2^m :=
        Nat.lt_of_le_of_lt (Nat.gcd_le_left _ (by omega)) (by omega)
      obtain ⟨r,hr⟩ := lower m _ (Nat.gcd_dvd_right _ _) gl
      have : c^(2^(m-1)) % q = 1 % q := by
        rw [hr,Nat.pow_mul,powMod,g1,← powMod,onePow]
      rw [half,q1] at this
      omega
    intro i j hi hj e
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (key i j h hj e).elim
    · exact h
    · exact (key j i h hi e.symm).elim

-- Proth's criterion.
theorem proth (k m c : Nat) (pos : 1 ≤ m) (kpos : 1 ≤ k) (small : k < 2^m)
    (wit : c^(2^(m-1)) % (k*2^m+1) = k*2^m) : Prime (k*2^m+1) := by
  have p2 : 2 ≤ 2^m := by
    have : 2^m = 2^(m-1)*2 := by rw [← Nat.pow_succ]; congr 1; omega
    have := Nat.two_pow_pos (m-1)
    omega
  refine ⟨?_,?_⟩
  · have : 1 ≤ k*2^m := Nat.mul_pos kpos (Nat.two_pow_pos m)
    omega
  · intro d hd
    by_cases d1 : d = 1
    · exact .inl d1
    · right
      obtain ⟨e,he⟩ := hd
      by_cases e1 : e = 1
      · rw [e1,Nat.mul_one] at he; exact he.symm
      · exfalso
        have ld := large k m c d _ pos rfl wit ⟨e,he⟩ d1
        have le := large k m c e _ pos rfl wit ⟨d,by rw [he,Nat.mul_comm]⟩ e1
        have big := Nat.mul_le_mul ld le
        rw [← he] at big
        have up : k*2^m + 2^m ≤ 2^m*2^m := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ small
        omega

-- Modulo a prime every nonzero residue has an inverse.
theorem inverse (n a : Nat) (pr : Prime n) (pos : 0 < a) (lt : a < n) : ∃ x, a*x % n = 1 := by
  have reach : ∀ m k : Nat, (∃ x, a*x % n = m % n) → (∃ y, a*y % n = k % n) →
      ∃ z, a*z % n = Nat.gcd m k % n := by
    intro m k
    induction m, k using Nat.gcd.induction with
    | H0 k => intro _ h; rw [Nat.gcd_zero_left]; exact h
    | H1 m k mpos ih =>
      intro hm hk
      rw [Nat.gcd_rec]
      refine ih ?_ hm
      obtain ⟨x,hx⟩ := hm
      obtain ⟨y,hy⟩ := hk
      refine ⟨y + x*((k/m)*(n-1)),?_⟩
      have e : k + m*((k/m)*(n-1)) = k%m + n*(m*(k/m)) := by
        obtain ⟨n',rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by have := pr.1; omega⟩
        have d := Nat.div_add_mod k m
        rw [Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul,← Nat.mul_assoc,Nat.mul_comm n' (m*(k/m))]
        omega
      rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (a*x),hy,hx,← Nat.mul_mod,
        ← Nat.add_mod,e,Nat.add_mul_mod_self_left]
  obtain ⟨z,hz⟩ := reach a n ⟨1,by rw [Nat.mul_one]⟩ ⟨0,by rw [Nat.mul_zero,Nat.mod_self,Nat.zero_mod]⟩
  have g : Nat.gcd a n = 1 := by
    rcases pr.2 _ (Nat.gcd_dvd_right a n) with h | h
    · exact h
    · have := Nat.gcd_le_left n pos
      omega
  rw [g,Nat.mod_eq_of_lt pr.1] at hz
  exact ⟨z,hz⟩

-- Repeated squaring modulo N.
def sq (N : Nat) : Nat → Nat → Nat
  | 0, b => b % N
  | j+1, b => sq N j (b*b % N)

theorem sqPow (N : Nat) : ∀ (j b : Nat), sq N j b = b^(2^j) % N := by
  intro j
  induction j with
  | zero => intro b; simp [sq]
  | succ j ih =>
    intro b
    rw [sq,ih,← powMod,← Nat.pow_two,← Nat.pow_mul,Nat.pow_succ,Nat.mul_comm]

theorem sqPowAt (N j b M : Nat) (hM : M = 2^j) : sq N j b = b^M % N := by
  subst hM; exact sqPow N j b

-- The criterion with the power of two named, so that no large power
-- is evaluated when it is applied.
theorem prothAt (k e c N M : Nat) (hM : M = 2^e) (hN : N = k*(M*2)+1) (kpos : 1 ≤ k)
    (small : k < M*2) (wit : c^M % N = N-1) : Prime N := by
  subst hM
  have p : 2^(e+1) = 2^e*2 := Nat.pow_succ ..
  rw [← p] at hN small
  subst hN
  exact proth k (e+1) c (Nat.succ_pos e) kpos small (by rw [Nat.add_sub_cancel]; exact wit)

-- A 521-bit Proth prime with 2^528 ≤ 129 order.
def order : Nat := 65315*2^505+1

set_option exponentiation.threshold 70000 in
theorem witness : sq order 504 (3^65315 % order) = order-1 := by decide +kernel

theorem orderForm : order = 65315*(2^504*2)+1 := by decide +kernel

theorem orderSmall : 65315 < 2^504*2 := by decide +kernel

theorem orderPrime : Prime order := by
  have key : ∀ M, M = 2^504 → Prime order := by
    intro M hM
    refine prothAt 65315 504 (3^65315 % order) order M hM ?_ (by decide) ?_ ?_
    · rw [hM]; exact orderForm
    · rw [hM]; exact orderSmall
    · exact (sqPowAt order 504 _ M hM).symm.trans witness
  exact key _ rfl

theorem orderSpan : 2^528 ≤ 129*order := by decide +kernel

theorem orderBig : 2^512 ≤ order := by decide +kernel

#print axioms orderPrime

attribute [irreducible] order
end Audit.Finite.Proth
