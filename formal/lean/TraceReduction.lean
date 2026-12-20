import ChallengeLog
set_option exponentiation.threshold 600
namespace Audit.Finite.Source
open Audit.Concrete
variable {A W : Type} (s : Source A W) (l : s.Law)

def collision (n : Nat) (xs : List Comparison) := ∃ i, matchesAt n xs i

-- Remaining distributional and algebraic obligations. In particular
-- digest, binding and challenge logs with their sizes are computed, not supplied.
structure Remaining (a : A) where
  digest : Layout (s.game l) .digest (2^512)
    (fun w => digestLog ((s.game l).run a w))
  roster : Checks (s.game l) a .roster (2^528)
  binding : Layout (s.game l) .binding (2^528)
    (fun w => Binding.log ((s.game l).run a w))
  challenge : Layout (s.game l) .challenge (2^256)
    (fun w => Challenge.log ((s.game l).run a w))
  scans : ∀ w ∈ (s.game l).xs,
    let x := (s.game l).run a w
    identity x = false →
    ¬ collision (2^512) (digestLog x) →
    ¬ collision s.n (roster.log w) →
    ¬ collision s.n (Binding.log x) →
    ¬ collision (2^256) (Challenge.log x) →
    (replay x).win = true → Extracts x

variable (a : A) (r : s.Remaining l a)
include r in
def digests : Checks (s.game l) a .digest (2^512) :=
  ⟨fun w => digestLog ((s.game l).run a w),fun _ => digestFits _,r.digest⟩

def bindings (r : s.Remaining l a) : Checks (s.game l) a .binding (2^528) :=
  ⟨fun w => Binding.log ((s.game l).run a w),fun _ => Binding.fits _,r.binding⟩

def challenges (r : s.Remaining l a) : Checks (s.game l) a .challenge (2^256) :=
  ⟨fun w => Challenge.log ((s.game l).run a w),fun _ => Challenge.fits _,r.challenge⟩

def catalogue (r : s.Remaining l a) : Catalogue (s.game l).xs (s.game l).p where
  zero := (s.game l).zeros a (s.draws l a)
  digest := (s.digests l a r).tests (2^512)
  roster := r.roster.tests s.n
  bind := (s.bindings l a r).tests s.n
  challenge := (s.challenges l a r).tests (2^256)
  nz := by simp only [Games.zeros,List.length_map,List.length_attach,List.length_range]; exact Nat.le_refl _
  nd := Nat.le_of_eq ((s.digests l a r).length _)
  nr := Nat.le_of_eq (r.roster.length _)
  nb := Nat.le_of_eq ((s.bindings l a r).length _)
  nc := Nat.le_of_eq ((s.challenges l a r).length _)

theorem bindingClean (r : s.Remaining l a) (w : W × W)
    (clean : ¬ bad (s.catalogue l a r) w)
    (xs ys : List (Input s.u)) (i : Input s.u)
    (splitAt : selected ((s.game l).run a w) = xs ++ i :: ys) :
    let x := (s.game l).run a w
    let st := process x.tape xs
    let z := answer x.tape st i
    let h := Binding.register x.tape st i z.tag (Binding.replayBook x.tape xs {} {})
    let Q := Binding.aggregate x.tape st i z.tag
    let raw := x.tape.binding (i.arg.U.x,i.arg.V.x,Q,i.arg.m)
    st.count.x.out = 0 → z.nested = true →
    ¬ Binding.Target x.tape s.u.s h (raw % x.tape.n) := by
  intro x st z h Q raw live fresh target
  have matchFound := Binding.detected x xs ys i splitAt live fresh target
  have order : x.tape.n = s.n := (s.game l).order a w
  rw [order] at matchFound
  obtain ⟨j,hj⟩ := matchFound
  exact clean (.inl (.inr ((s.bindings l a r).cover s.n w j hj)))

#print axioms bindingClean

theorem challengeClean (r : s.Remaining l a) (w : W × W)
    (clean : ¬ bad (s.catalogue l a r) w)
    (xs ys : List (Input s.u)) (i : Input s.u)
    (splitAt : selected ((s.game l).run a w) = xs ++ i :: ys) :
    let x := (s.game l).run a w
    let q := Challenge.before x xs i
    (process x.tape xs).count.x.out = 0 → q.2 = true →
    ¬ Challenge.Target q.1 s.u.s (x.tape.challenge q.1.key % 2^256) := by
  intro x q live fresh target
  obtain ⟨j,hj⟩ := Challenge.detected x xs ys i splitAt live fresh target
  exact clean (.inr ((s.challenges l a r).cover (2^256) w j hj))

#print axioms challengeClean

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
      exact clean (.inl (.inr ((s.bindings l a r).cover _ w i h)))
    · rintro ⟨i,h⟩
      exact clean (.inr ((s.challenges l a r).cover _ w i h))

theorem reduction (r : s.Remaining l a) :
    let g := s.game l
    g.family.shift (g.family.probability (g.family.realWin a)) ≤
      g.family.probability (fun w => recovered (g.run a w)) :=
  (s.game l).reduction a (s.evidence l a r)

#print axioms marginal
#print axioms digestFits
#print axioms reduction
end Audit.Finite.Source
