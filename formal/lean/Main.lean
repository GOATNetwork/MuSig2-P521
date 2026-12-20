import Output
import Instantiation
namespace Audit.Exact
open Concrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

-- Execution never emits a reserved vector. Only words in a successful
-- return are charged for transfer. The local schedule remains an upper
-- tariff for the typed operations, not wall-clock execution time.
def returned {u} (x : Path u) :=
 ((output x).payload.map List.length).getD 0
theorem sentBound {u} (x : Path u) : returned x ≤ (outcome x).emitted := by
 rw [returned,outputOK]
 change ((haltImage u.w (outcome x)).payload.map List.length).getD 0 ≤ (outcome x).emitted
 unfold outcome terminalRun
 split
 · dsimp only
   split
   · split <;> simp [haltImage,packList]
   · simp [haltImage,stop]
 · simp [haltImage,stop]

def budgetedCost {u} (x : Path u) :=
 let f := boot x
 let z := output x
 let pre := if identity x then 50+u.d*25 else 57+u.d*25
 let post := if f.pc = .rank then endFee u.p else 0
 x.time + 1462 + pre + f.charge + post +
    (f.transferred + u.d + returned x + (val f.shares + val z.extra)*(u.p+2))

theorem dominated {u} (x : Path u) : budgetedCost x ≤ transcriptCost x := by
 have h := sentBound x
 have hp := finalPC (replay x) (closedRun _ _)
 simp only [budgetedCost,bootOK,outputOK,encode,haltImage,unpack (radix u),hp,transcriptCost]
 omega

theorem lemma7 {u} (x : Path u) (ok : accepted x) :
 boot x = encode u (replay x) ∧
 load (boot x).bank = (replay x).db ∧
 (boot x).replies.map receive = (replay x).answers ∧
 decodeOutput x = (outcome x).result ∧
 budgetedCost x ≤ x.time + overhead u := by
 refine ⟨bootOK x,?_,repliesOK x,dataOK x, Nat.le_trans (dominated x) (lemma7_concrete x ok)⟩
 rw [bootOK]; exact loadStore (radix u) _

def success {u} (x : Path u) :=
 decodeOutput x = some ((List.range u.d).map (fun j => x.tape.log (x.tape.Y (j+1))))
theorem eventEq {u} (x : Path u) : success x = recovered x := by
 rw [success,recovered,dataOK]

variable {A World P : Type} [LE P] (f : Family A World P)
theorem corollary1 (T : Nat)
 (probabilityReduction : ∀ a, f.shift (f.probability (f.realWin a)) ≤
    f.probability (fun w => recovered (f.run a w)))
 (hard : ∀ a n, n < T → (∀ w, budgetedCost (f.run a w) ≤ n) →
    ¬ f.shift f.half ≤ f.probability (fun w => success (f.run a w))) :
 let g := familyGame f
 let U := max 1 (T - overhead f.budget)
 AtThreshold g U ∧
 (∀ k, 2^k + overhead f.budget ≤ T → AtThreshold g (2^k)) ∧
 ((¬ ∃ n, Qualifies g n) ∨
 ∃ t, Qualifies g t ∧ AtThreshold g t ∧ U ≤ t ∧ U.log2 ≤ t.log2) := by
 apply corollary1_family f T probabilityReduction
 intro a n hn hb
 have h := hard a n hn (fun w => Nat.le_trans (dominated _) (hb w))
 simp only [eventEq] at h
 exact h

#print axioms lemma7
#print axioms corollary1
end Audit.Exact
