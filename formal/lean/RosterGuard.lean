import RosterSlope
namespace Audit.Finite.Rows.RosterProof
open Audit.Concrete RosterLog Sessions
set_option maxHeartbeats 2000000
variable {u : Budget}

def Stable (x : Path u) (h : Challenge.History) (cs : List Column) (v : Vec) :=
  ∀ j < u.s, if memberK cs (2*j+2) then
    product x.tape.n h cs j = some (weight x j % x.tape.n)
  else v (2*j+2)%x.tape.n = 0

theorem products (x : Path u) (pos : 0 < x.tape.n) (h : Challenge.History)
    (cs : List Column) (v : Vec) (stable : Stable x h cs v) (k : Nat) (le : k ≤ u.s) :
    ∃ hs, (List.range k).mapM (product x.tape.n h cs) = some hs ∧ hs.length = k ∧
      (slope x.tape.n hs v + total (correction x v) k)%x.tape.n = v 1%x.tape.n := by
  induction k with
  | zero => exact ⟨[],rfl,rfl,by simp [slope,total]⟩
  | succ k ih =>
    obtain ⟨hs,map,len,eq⟩ := ih (by omega)
    have step := stable k le
    have existsB : ∃ b, product x.tape.n h cs k = some b ∧
        b*v (2*k+2)%x.tape.n = correction x v k%x.tape.n := by
      split at step
      · exact ⟨_,step,Nat.mod_mul_mod _ _ _⟩
      · rename_i no
        refine ⟨0,?_,?_⟩
        · simp [product,no]
        unfold correction
        rw [← Nat.mul_mod_mod (weight x k),step,Nat.mul_zero,Nat.zero_mul]
    obtain ⟨b,hit,term⟩ := existsB
    refine ⟨hs++[b],?_,by simp [len],?_⟩
    · rw [List.range_succ,List.mapM_append,map]
      simp [hit]
    rw [slopeAdd,len,total]
    exact (restoreSum pos term).trans eq

-- The list snapshot has to agree on the products of active columns,
-- not on the complete history or on the order of deliveries.
def Snapshot (x : Path u) (l : Challenge.Registered) :=
  ∃ (xs ys : List (Input u)) (i : Input u),
    let s := process x.tape xs
    let h := replayBook x.tape xs {} {}
    selected x = xs ++ i::ys ∧ s.count.x.out = 0 ∧
    fresh x.tape s i (answer x.tape s i) ∧
    l.l = (roster x.tape s.db i.arg.ps).2.1 ∧
    Stable x h.hist (columns x.tape i.arg.ps) l.l.v

theorem guard (x : Path u) (ar : Arithmetic x.tape)
    (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (clean : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j)
    (l : Challenge.Registered) (snap : Snapshot x l) : KeyGuard x l := by
  obtain ⟨xs,ys,i,part,live,init,eq,stable⟩ := snap
  let t := x.tape
  let st := process t xs
  let h := replayBook t xs {} {}
  let cs := columns t i.arg.ps
  have free : unseen t i.arg.ps h :=
    Classical.byContradiction (fun bad => digest (screened x xs ys i part live init bad))
  have pos := Nat.lt_trans Nat.zero_lt_one ar.one
  obtain ⟨hs,map,_,balance⟩ := products x pos h.hist cs l.l.v stable u.s (by omega)
  have eligible := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp init).1).2
  have miss := (Bool.and_eq_true_iff.mp init).2
  let f := fun a : Column => slope t.n hs a.vec
  have witness : ∃ c ∈ cs, f c%t.n ≠ 0 := by
    obtain ⟨c,mem,unitVec⟩ := honest t i.arg.ps eligible
    refine ⟨c,mem,?_⟩
    unfold f
    rw [unitVec,basisSlope _ _ _ (fun j => by simp [unit,show 2*j+2 ≠ 1 by omega])]
    simp [unit,t,Nat.mod_eq_of_lt ar.one]
  have nz : RosterProof.sum t.n f cs ≠ 0 := by
    apply nonzero t ar cs (indexND _ _) (fixed _ _) f witness
    intro z test hit
    apply clean
    apply detected x xs ys i part live init free z _ hit
    apply Target.final
    unfold third
    rw [map]
    exact test
  have vec := rosterVector t st.db i.arg.ps miss eligible
  have nonzeroSlope : slope t.n hs l.l.v%t.n ≠ 0 := by
    rw [eq,vec,weighted t pos]
    exact nz
  intro zero
  have h0 := balance.trans zero
  have cancelEq := cancel _ _ 0 _ pos (h0.trans (by rw [Nat.zero_add]))
  exact nonzeroSlope (cancelEq.trans (Nat.zero_mod _))

#print axioms guard
end Audit.Finite.Rows.RosterProof
