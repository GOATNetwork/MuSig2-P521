import Digest
set_option exponentiation.threshold 600
namespace Audit.Finite.Source
open Audit.Concrete
variable {A W : Type} (s : Source A W) (l : s.Law)

def collision (n : Nat) (xs : List Comparison) := ∃ i, matchesAt n xs i

-- Remaining distributional and algebraic obligations. In particular
-- the digest log and its size are computed, not supplied.
structure Remaining (a : A) where
  digest : Layout (s.game l) .digest (2^512)
    (fun w => digestLog ((s.game l).run a w))
  roster : Checks (s.game l) a .roster (2^528)
  binding : Checks (s.game l) a .binding (2^528)
  challenge : Checks (s.game l) a .challenge (2^256)
  scans : ∀ w ∈ (s.game l).xs,
    let x := (s.game l).run a w
    identity x = false →
    ¬ collision (2^512) (digestLog x) →
    ¬ collision s.n (roster.log w) →
    ¬ collision s.n (binding.log w) →
    ¬ collision (2^256) (challenge.log w) →
    (replay x).win = true → Extracts x

variable (a : A) (r : s.Remaining l a)
include r in
def digests : Checks (s.game l) a .digest (2^512) :=
  ⟨fun w => digestLog ((s.game l).run a w),fun _ => digestFits _,r.digest⟩

def catalogue (r : s.Remaining l a) : Catalogue (s.game l).xs (s.game l).p where
  zero := (s.game l).zeros a (s.draws l a)
  digest := (s.digests l a r).tests (2^512)
  roster := r.roster.tests s.n
  bind := r.binding.tests s.n
  challenge := r.challenge.tests (2^256)
  nz := by simp only [Games.zeros,List.length_map,List.length_attach,List.length_range]; exact Nat.le_refl _
  nd := Nat.le_of_eq ((s.digests l a r).length _)
  nr := Nat.le_of_eq (r.roster.length _)
  nb := Nat.le_of_eq (r.binding.length _)
  nc := Nat.le_of_eq (r.challenge.length _)

def evidence (r : s.Remaining l a) : (s.game l).Evidence a where
  tests := s.catalogue l a r
  draws := s.draws l a
  coordinates := rfl
  view := by
    intro w _ h
    rw [s.view l a w h]
    exact ⟨rfl,rfl⟩
  scans := by
    intro w hw clean
    unfold bad at clean
    apply r.scans w hw
    · cases h : identity ((s.game l).run a w) with
      | false => rfl
      | true => exact False.elim (clean (.inl (.inl (.inl (.inl
          ((s.game l).identityCovered a (s.draws l a) w h))))))
    · rintro ⟨i,h⟩
      exact clean (.inl (.inl (.inl (.inr ((s.digests l a r).cover _ w i h)))))
    · rintro ⟨i,h⟩
      exact clean (.inl (.inl (.inr (r.roster.cover _ w i h))))
    · rintro ⟨i,h⟩
      exact clean (.inl (.inr (r.binding.cover _ w i h)))
    · rintro ⟨i,h⟩
      exact clean (.inr (r.challenge.cover _ w i h))

theorem reduction (r : s.Remaining l a) :
    let g := s.game l
    g.family.shift (g.family.probability (g.family.realWin a)) ≤
      g.family.probability (fun w => recovered (g.run a w)) :=
  (s.game l).reduction a (s.evidence l a r)

#print axioms marginal
#print axioms digestFits
#print axioms reduction
end Audit.Finite.Source
