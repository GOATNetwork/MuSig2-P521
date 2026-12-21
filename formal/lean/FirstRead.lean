import FreshCharge
namespace Audit.Finite.Selection
open Audit.Concrete Adaptive
variable {u : Budget}

-- A single original transition. The premise refers to the cache AFTER
-- that transition, so induction can run backwards from a fresh charge.
def Local (u : Budget) (k : Kind) (q : Address) (t t' : Tape) :=
  ∀ (st : DriverState) (i : Input u) (h : state k),
    st.count.x.out = 0 →
    absent (stepRequest t st i) k q (advanceBook k t st i h) →
    absent st k q h ∧ stepRequest t st i = stepRequest t' st i ∧
      advanceBook k t st i h = advanceBook k t' st i h

theorem extend {t t' : Tape} {st : DriverState} {xs : List (Input u)} {i : Input u}
    (old : unchanged t t' st xs)
    (eq : stepRequest t (xs.foldl (stepRequest t) st) i =
      stepRequest t' (xs.foldl (stepRequest t) st) i) :
    unchanged t t' st (xs ++ [i]) := by
  induction xs generalizing st with
  | nil => exact ⟨eq,True.intro⟩
  | cons a xs ih => exact ⟨old.1,ih old.2 eq⟩

theorem backwards {k q t t'} (one : Local u k q t t') (xs : List (Input u))
    (miss : absent (process t xs) k q (prior k t xs)) :
    unchanged t t' {} xs ∧ prior k t xs = prior k t' xs ∧ process t xs = process t' xs := by
  generalize h : xs.reverse = ys
  have eq : xs = ys.reverse := by rw [← h,List.reverse_reverse]
  rw [eq] at miss ⊢
  clear h eq xs
  induction ys with
  | nil => cases k <;> exact ⟨True.intro,rfl,rfl⟩
  | cons i ys ih =>
    rw [List.reverse_cons] at miss ⊢
    let xs := ys.reverse
    have sn (s : Tape) : process s (xs ++ [i]) = stepRequest s (process s xs) i := by
      simp [process,List.foldl_append]
    rw [sn,snoc] at miss
    rw [sn,sn,snoc,snoc]
    by_cases live : (process t xs).count.x.out = 0
    · rw [if_pos live] at miss
      obtain ⟨prev,eq,book⟩ := one _ _ _ live miss
      obtain ⟨safe,old,same⟩ := ih prev
      rw [← same,if_pos live,if_pos live,← old]
      exact ⟨extend safe eq,book,eq⟩
    · rw [if_neg live] at miss
      have stop (s : Tape) : stepRequest s (process t xs) i = process t xs := if_neg live
      rw [stop] at miss
      obtain ⟨safe,old,same⟩ := ih miss
      rw [← same,if_neg live,if_neg live,stop,stop]
      exact ⟨extend safe ((stop t).trans (stop t').symm),old,rfl⟩

namespace Model
variable {A W C : Type} {g : Games A W} {a : A} (p : Model g a C)

def Distinct := ∀ c t (xs ys : List (Input g.budget)) (i : Input g.budget),
    let x := g.run a (p.source.embed c t)
    selected x = xs ++ i::ys →
    (process x.tape xs).count.x.out = 0 →
    RosterLog.fresh x.tape (process x.tape xs) i (answer x.tape (process x.tape xs) i) →
    (names i.arg.ps).Nodup

def LocalLaw := ∀ c t k q v st (i : Input g.budget),
    Draw (g.run a (p.source.embed c t)).tape st i k q →
    Local g.budget k q (g.run a (p.source.embed c t)).tape
      (g.run a (p.source.embed c (put t q v))).tape

theorem chronologyOfLocal (nd : p.Distinct) (law : p.LocalLaw) : p.Chronology := by
  intro c k t q v hit
  let x := g.run a (p.source.embed c t)
  obtain ⟨xs,i,ys,parts,live,charge,last⟩ := lastCharge x k q hit
  have distinct := nd c t xs ys i parts live
  obtain ⟨draw,miss⟩ := emitted k q _ _ _ _ distinct charge
  obtain ⟨safe,hist,_⟩ := backwards (law c t k q v _ _ draw) xs miss
  exact ⟨⟨xs,i,⟨ys,parts⟩,safe,live,hist,draw,fun z hz eq => last ⟨z,hz,eq⟩⟩⟩
#print axioms chronologyOfLocal
end Model
end Audit.Finite.Selection
