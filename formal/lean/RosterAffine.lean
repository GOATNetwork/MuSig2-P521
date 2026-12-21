import RosterLog
import FinalCheck
namespace Audit.Finite.Rows.RosterProof
open Audit.Concrete RosterLog
set_option maxHeartbeats 2000000

def sum (n : Nat) (f : Column → Nat) (cs : List Column) :=
  cs.foldl (fun a c => (a+c.raw*f c)%n) 0

def rest (n : Nat) (f : Column → Nat) (j : Nat) (cs : List Column) :=
  cs.foldl (fun a c => if c.index = j then a else (a+c.raw*f c)%n) 0

theorem excludeCol (n : Nat) (f : Column → Nat) (j : Nat) (cs : List Column)
    (h : ∀ c ∈ cs, c.index ≠ j) : rest n f j cs = sum n f cs := by
  obtain ⟨ys,rfl⟩ : ∃ ys, cs = ys.reverse := ⟨cs.reverse,by simp⟩
  induction ys with
  | nil => rfl
  | cons c ys ih =>
    simp only [List.reverse_cons] at *
    let xs := ys.reverse
    have a := ih (fun k hk => h k (by simp [hk]))
    have b := h c (by simp)
    unfold sum rest at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,if_neg b,a]

theorem remove (n : Nat) (f : Column → Nat) (p : Column) (cs : List Column)
    (nd : (cs.map Column.index).Nodup) (mem : p ∈ cs) :
    (rest n f p.index cs + f p*p.raw)%n = sum n f cs := by
  obtain ⟨ys,rfl⟩ : ∃ ys, cs = ys.reverse := ⟨cs.reverse,by simp⟩
  induction ys with
  | nil => contradiction
  | cons c ys ih =>
    simp only [List.reverse_cons] at *
    let xs := ys.reverse
    rw [List.map_append] at nd
    have hr := List.pairwise_append.mp nd
    have absent : ∀ b ∈ xs, b.index ≠ c.index := fun b hb =>
      hr.2.2 _ (List.mem_map.mpr ⟨b,hb,rfl⟩) c.index (by simp)
    have nx : (xs.map Column.index).Nodup := hr.1
    rcases List.mem_append.mp mem with old|last
    · have ne := Ne.symm (absent p old)
      have a := ih nx old
      unfold sum rest at *
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,if_neg ne]
      rw [Nat.mod_add_mod,Nat.add_right_comm,← Nat.mod_add_mod,a]
    · have := List.mem_singleton.mp last
      subst p
      have a := excludeCol n f c.index ys.reverse absent
      unfold sum rest at *
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,if_true,a]
      rw [Nat.mul_comm]

theorem nonzero (t : Tape) (ar : Arithmetic t) (cs : List Column)
    (nd : (cs.map Column.index).Nodup)
    (fixed : ∀ c ∈ cs, c.index = 1 → c.raw = 1)
    (f : Column → Nat) (someSlope : ∃ c ∈ cs, f c%t.n ≠ 0)
    (clean : ∀ z, affine t cs f 0 = some z → z.raw%t.n ≠ z.target) :
    sum t.n f cs ≠ 0 := by
  let pred := fun c : Column => c.index != 1 && f c % t.n != 0
  intro zero
  have pos := Nat.lt_trans Nat.zero_lt_one ar.one
  cases e : cs.find? pred with
  | some p =>
    have hit := List.find?_some e
    simp [pred] at hit
    let b := f p
    let a := rest t.n f p.index cs
    have eq : (a+b*p.raw)%t.n = 0 := (remove _ _ p cs nd (List.mem_of_find?_eq_some e)).trans zero
    have root := affineRoot ar ⟨t.n,t.inv,(0,0,[]),unit 0,none,[],[]⟩ rfl rfl
      a b (p.raw%t.n) (Nat.mod_lt _ pos) hit.2 (by rw [← Nat.add_mod_mod a,Nat.mul_mod_mod,Nat.add_mod_mod]; exact eq)
    apply clean ⟨p.raw,(Challenge.sub t.n 0 a*t.inv (b%t.n))%t.n,
      .weight p.addr.1 p.addr.2⟩
    · unfold affine; rw [e]; rfl
    · simp only [Challenge.root] at root
      rw [if_neg hit.2] at root
      exact (Option.some.inj root).symm
  | none =>
    obtain ⟨p,mem,nz⟩ := someSlope
    have off := List.find?_eq_none.mp e
    have pi : p.index = 1 := by
      have := off p mem
      simp [pred,nz] at this
      exact this
    have a : rest t.n f p.index cs = 0 := by
      suffices aux : ∀ xs : List Column, (∀ c ∈ xs, ¬ pred c) → rest t.n f p.index xs = 0 from aux cs off
      intro xs
      obtain ⟨zs,rfl⟩ : ∃ zs, xs = zs.reverse := ⟨xs.reverse,by simp⟩
      induction zs with
      | nil => exact fun _ => rfl
      | cons c zs ih =>
        rw [List.reverse_cons]
        let ys := zs.reverse
        intro h
        have z := ih (fun d hd => h d (by simp [hd]))
        unfold rest at *
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,z]
        split
        · rfl
        · rename_i ne
          have no := h c (by simp)
          rw [pi] at ne
          simp [pred,ne] at no
          simp [← Nat.mul_mod_mod c.raw (f c),no]
    have eq := remove t.n f p cs nd mem
    rw [a,fixed p mem pi,Nat.mul_one,Nat.zero_add,zero] at eq
    exact nz eq

theorem indexND (t : Tape) (ps : List Point) :
    ((columns t ps).map Column.index).Nodup := by
  unfold columns
  rw [List.map_map]
  change (ps.zipIdx.map Prod.snd).Nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

theorem fixed (t : Tape) (ps : List Point) :
    ∀ c ∈ columns t ps, c.index = 1 → c.raw = 1 := by
  intro c mem
  obtain ⟨⟨a,j⟩,_,rfl⟩ := List.mem_map.mp mem
  simp; intro a b; contradiction

theorem honest (t : Tape) (ps : List Point) (elig : eligible t ps) :
    ∃ c ∈ columns t ps, c.vec = unit 1 := by
  obtain ⟨p,hp,e⟩ := List.mem_map.mp (List.contains_iff_mem.mp elig)
  have m : p ∈ ps.zipIdx.map Prod.fst := by simpa using hp
  obtain ⟨⟨a,j⟩,ha,rfl⟩ := List.mem_map.mp m
  change a.x = t.Y 1 at e
  exact ⟨_,List.mem_map.mpr ⟨(a,j),ha,rfl⟩,by simp [e]⟩

#print axioms nonzero
end Audit.Finite.Rows.RosterProof
