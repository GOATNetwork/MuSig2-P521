import EndToEnd
namespace Audit.Concrete
open Plan
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def fees : List Op → Nat
 | [] => 0
 | o::q => fee o + fees q
theorem execFees (c os) : exec c os = c + fees os := by
 induction os generalizing c with
 | nil => simp [exec,fees]
 | cons x xs ih => simp [exec,fees,ih,step,Nat.add_assoc]
def emitted (i j : Nat) := (segment i j).flatMap (compile .init)
def paid (i j : Nat) := fees (emitted i j)
def fuel : Plan → Nat
 | .block i j => paid i j
 | .seq x y => fuel x + fuel y
 | .loop n x => n * fuel x
 | .alt x _ => fuel x

-- A static inequality on expressions. No machine run is constructed.
theorem paidLE (i j) : paid i j ≤ sum i j := by
 have hs : ∀ s ∈ segment i j, s ∈ rows := fun _ h =>
   List.mem_of_mem_drop (List.mem_of_mem_take h)
 have h : ∀ ss, Lines ss (List.flatMap (compile .init) ss) := by
   intro ss
   induction ss with
   | nil => exact .nil
   | cons x xs ih =>
     rw [List.flatMap_cons]
     exact .more .init (List.Sublist.refl _) ih
 have hh := linesBound (h _) hs
 have he := instrBound (emitted i j) 0
 rw [execFees, Nat.zero_add, Nat.zero_add] at he
 exact Nat.le_trans he hh
theorem staticLE (p : Plan) : fuel p ≤ wc p := by
 induction p with
 | block i j => exact paidLE i j
 | seq _ _ h k => exact Nat.add_le_add h k
 | loop n _ h => exact Nat.mul_le_mul_left n h
 | alt _ _ h _ => exact Nat.le_trans h (Nat.le_max_left _ _)
end Audit.Concrete
