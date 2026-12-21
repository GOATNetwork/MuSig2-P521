import Registration
namespace Audit.Finite.Rows.RosterProof
open Audit.Concrete RosterLog Sessions
variable {u : Budget}
set_option maxHeartbeats 3000000

def Early (x : Path u) (l : Challenge.Registered) (w : Challenge.Prior)
    (o : Challenge.Registered) :=
  ∀ (xs ys : List (Input u)) (i : Input u), selected x = xs ++ i::ys →
    (process x.tape xs).count.x.out = 0 → RecordAt x.tape (process x.tape xs) i l →
    let h := Challenge.replayHistory x.tape xs {} {}
    w ∈ h.prior ∧ owner h w = some o

def Timely (x : Path u) (p : Challenge.Cut) (l : Challenge.Registered) :=
  ∀ j < u.s, let i := 2*j+2
    (Challenge.inK l i = true ∨ p.nonce i ≠ 0) →
      Anchor p l i ∧ ∃ w ∈ p.prior, Challenge.qualify p l i w ∧
        ∃ o, Challenge.known p w.key.2.1 = some o ∧
          o.l.alpha*w.c%p.n = weight x j%p.n ∧
          (Challenge.inK l i → Early x l w o)

theorem earlyProduct (t : Tape) (ar : Arithmetic t) (h : Challenge.History)
    (p : Challenge.Cut) (m : p.n = t.n) (l : Challenge.Registered)
    (cs : List Column) (pointsEq : l.points = cs.map Column.vec)
    (j : Nat) (inside : Challenge.inK l (2*j+2)) (anchor : Anchor p l (2*j+2))
    (nd : (h.prior.map Challenge.Prior.b).Nodup) (bound : ∀ z ∈ h.prior, z.b < t.n)
    (w : Challenge.Prior) (hw : w ∈ h.prior) (yes : Challenge.qualify p l (2*j+2) w)
    (o : Challenge.Registered) (own : owner h w = some o) :
    product t.n h cs j = some (o.l.alpha*w.c%t.n) := by
  let i := 2*j+2
  have col : memberK cs i := by
    simpa [i,Challenge.inK,pointsEq,List.any_map,Function.comp_def,memberK] using inside
  have matchW := (Bool.and_eq_true_iff.mp yes).2
  rw [if_pos inside,pointsEq,List.all_map,m] at matchW
  unfold Anchor at anchor
  rw [if_pos inside,pointsEq,m] at anchor
  obtain ⟨v,hv,ne⟩ := anchor
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  let pred := fun z : Challenge.Prior => (owner h z).isSome &&
    cs.all (fun b => b.vec (i+1) == z.b*b.vec i%t.n)
  have hit : pred w := Bool.and_eq_true_iff.mpr ⟨by simp [own],matchW⟩
  have single : h.prior.filter pred = [w] := by
    apply uniqueFilter h.prior pred nd w hw hit
    intro z hz good
    have hz' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 a ha
    have hw' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hit).2 a ha
    exact cancelFactor ar _ _ _ (bound z hz) (bound w hw) ne
      ((eq_of_beq hz').symm.trans (eq_of_beq hw'))
  unfold pred i at single
  unfold i at col
  simp [product,col,single,own]

theorem materialize (x : Path u) (ar : Arithmetic x.tape)
    (clean : ¬ ∃ j, matchesAt x.tape.n (Binding.log x) j)
    (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (p : Challenge.Cut) (eqP : p = (Challenge.before x xs i).1)
    (l : Challenge.Registered) (known : Challenge.known p p.key.2.1 = some l)
    (timely : Timely x p l) :
    (∀ j < u.s, MatchAt x p l j) ∧ Snapshot x l := by
  have m : p.n = x.tape.n := by
    rw [eqP]; simp only [Challenge.before,Challenge.schedule,Challenge.prepare]; split <;> rfl
  have mem : l ∈ (Challenge.before x xs i).1.lists := by
    rw [← eqP]; exact List.mem_of_find?_eq_some known
  obtain ⟨pre,post,k,part',live',reg⟩ := registration x xs ys i part live l mem
  let st := process x.tape pre
  let cs := columns x.tape k.arg.ps
  let h := Challenge.replayHistory x.tape pre {} {}
  have kin (c) : Challenge.inK l c = memberK cs c := by
    simp [Challenge.inK,reg.2.2,List.any_map,Function.comp_def,cs,memberK]
  have off (c) (z : Challenge.inK l c = false) : l.l.v c = 0 := by
    have e := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp reg.1).1).2
    have miss := (Bool.and_eq_true_iff.mp reg.1).2
    rw [reg.2.1,rosterVector x.tape st.db k.arg.ps miss e]
    exact outside _ _ _ ((kin c).symm.trans z)
  constructor
  · intro j hj
    refine ⟨fun z => by rw [off _ z,Nat.zero_mod],?_⟩
    intro needed
    obtain ⟨anchor,w,hw,q,o,own,weightEq,_⟩ := timely j hj needed
    exact ⟨anchor,w,hw,q,o,own,weightEq⟩
  refine ⟨pre,post,k,part',live',reg.1,reg.2.1,?_⟩
  intro j hj
  rw [historyEq,← kin]
  split
  · rename_i inside
    obtain ⟨anchor,w,_,q,o,_,weightEq,early⟩ := timely j hj (.inl inside)
    obtain ⟨hw,own⟩ := early inside pre post k part' live' reg
    have sync := alignedPrefix x (Nat.lt_trans Nat.zero_lt_one ar.one) clean pre (k::post) part'
    have nd : (h.prior.map Challenge.Prior.b).Nodup := sync.1.symm ▸ sync.2.1
    have bound (z) (hz : z ∈ h.prior) : z.b < x.tape.n := by
      apply sync.2.2; rw [← sync.1]; exact List.mem_map.mpr ⟨z,hz,rfl⟩
    rw [m] at weightEq
    exact (earlyProduct _ ar h p m l cs reg.2.2 j inside anchor nd bound w hw q o own).trans
      (congrArg some weightEq)
  · rename_i no
    rw [off _ (by simpa using no),Nat.zero_mod]

#print axioms materialize
end Audit.Finite.Rows.RosterProof
