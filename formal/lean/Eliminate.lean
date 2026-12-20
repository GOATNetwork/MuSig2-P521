import Control
namespace Audit.Exact
open Concrete
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
abbrev Rows (w : Nat) := Nat → Regs w
def matrix (w) (a : Matrix) : Rows w := fun i => packV w (a i)
def inspect {w} (a : Rows w) : Matrix := fun i => readV (a i)
theorem inspectOK {w} (h : 1 < 2^w) (a) : inspect (matrix w a) = a :=
 funext (fun i => vector h (a i))
structure Scratch (w : Nat) where
 mem : Rows w
 height : Cell w
 gaps : List (Cell w)
def packed (w) (s : PivotState) : Scratch w :=
 ⟨matrix w s.A,enc w s.h,packList w s.missing⟩

def pivot {w} (t : Tape) (r : Nat) (s : Scratch w) (j : Nat) : Scratch w :=
 let h := val s.height
 let k := h+1
 let candidates := (List.range (r-h)).map (·+k)
 match candidates.find? (fun i => val (s.mem i j) != 0) with
 | none => {s with gaps := enc w j :: s.gaps}
 | some i =>
   let sw := put (put s.mem i (s.mem k)) k (s.mem i)
   let inv := t.inv (val (sw k j))
   let norm := fun c => (val (sw k c)*inv)%t.n
   let next := fun l c => if l=k then enc w (norm c) else
     enc w ((val (sw l c)+t.n - (val (sw l j)*norm c)%t.n)%t.n)
   {s with mem := next, height := enc w k}

theorem swapOK (w a i k) :
 put (put (matrix w a) i (matrix w a k)) k (matrix w a i) =
 matrix w (put (put a i (a k)) k (a i)) := by
 funext l; by_cases hl : l=k <;> by_cases hi : l=i <;> simp [matrix,put,hl,hi] <;> split <;> rfl
theorem pivotOK {w} (hw : 1 < 2^w) (t r s j) :
 pivot t r (packed w s) j = packed w (column t r s j) := by
 have hr (a : Matrix) (i c) : val (matrix w a i c) = a i c := unpack hw _
 simp only [pivot,packed,unpack hw,hr,swapOK,column]
 cases hf : ((List.range (r-s.h)).map (·+(s.h+1))).find? (fun i => s.A i j != 0) <;> simp only [hf] <;> first | rfl | (congr 1; funext l c; dsimp [matrix,packV]; split <;> rfl)

def eliminate {w} (t : Tape) (r : Nat) (a : Rows w) (d : Nat) :=
 ((List.range d).map (·+1)).foldl (pivot t r) ⟨a,[],[]⟩

theorem scanOK {w} (hw : 1 < 2^w) (t r a d) :
 eliminate t r (matrix w a) d = packed w (scan t r a d) := by
 induction d with
 | zero =>
   have hz : enc w 0 = [] := by rw [enc,dif_neg (by omega)]
   simp [eliminate,packed,scan,hz,packList]
 | succ d ih =>
   simp only [scan,eliminate,List.range_succ,List.map_append,List.map_singleton,
     List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
   rw [ih,pivotOK hw]

def extend (u : Budget) (t : Tape) (n : Nat) (a : Rows u.w) (gaps : List (Cell u.w)) :=
 (gaps.map val).reverse.zipIdx.foldl (fun m (j,k) =>
    put m (n+2+k) (packV u.w (fun c => if c=u.p then t.log (t.Y j) else unit j c))) a

theorem extendOK (u : Budget) (t : Tape) (s : DriverState) (xs) :
 extend u t s.count.x.delivered (matrix u.w s.db.F) (packList u.w xs) =
 matrix u.w (complete u t s xs) := by
 unfold extend complete
 rw [readList (radix u)]
 generalize xs.reverse.zipIdx = js
 generalize s.db.F = a
 induction js generalizing a with
 | nil => rfl
 | cons pair js ih =>
   cases pair
   simp only [List.foldl_cons]
   rw [← ih]
   congr 1
   funext l; simp only [matrix,put]; split <;> rfl
#print axioms scanOK
end Audit.Exact
