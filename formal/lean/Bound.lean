import Cost
namespace Audit
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem raw (u : Budget) (e : Work) (v : Valid u e) :
 wc (body u e) ≤ 6018*u.K+344*u.p*u.K+2272*u.w*u.K+2416*u.p^3 := by
 simp [body,init,driver,intern,lists,bindings,trie,solve,counted,one,row,wc]
 simp only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
 rw [Nat.mul_left_comm e.x.q 38, Nat.mul_left_comm e.keys 36,
     Nat.mul_left_comm e.x.binds 36,Nat.mul_left_comm u.w 4,
     Nat.mul_left_comm u.w 56,Nat.mul_left_comm u.w 2272]
 obtain ⟨hq,hs,hl,hb,hc,hw,hk,hpaths,_⟩ := roots v
 have hD : u.D ≤ u.D * u.N := Nat.le_mul_of_pos_right _ (by have := u.nOK; omega)
 have ha : u.K = u.L + (u.D*u.N+u.h+u.B+u.C)+u.d+1 := rfl
 have hd : u.d ≤ u.p := by unfold Budget.p; omega
 have hP : 1 ≤ u.p := by unfold Budget.p; omega
 have h2 : u.p ≤ u.p*u.p := Nat.le_mul_of_pos_right _ hP
 have h3 : u.p*u.p ≤ u.p*(u.p*u.p) := Nat.mul_le_mul_left _ h2
 have hq' := Nat.mul_le_mul (show e.x.q ≤ u.K by omega) hd
 have hk' := Nat.mul_le_mul_right u.p (show e.keys ≤ u.K by omega)
 have hb' := Nat.mul_le_mul_right u.p (show e.x.binds ≤ u.K by omega)
 have hw' := Nat.mul_le_mul_left u.w hpaths
 rw [Nat.mul_left_comm u.w 2] at hw'
 omega
