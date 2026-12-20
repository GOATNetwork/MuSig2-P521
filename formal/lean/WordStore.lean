import Simulation
namespace Audit.Exact
open Concrete
set_option maxHeartbeats 3000000
-- A logical cell contains an exact radix-2^w value. The register machine
-- has no implicit reduction of the arbitrary natural-number tape.
abbrev Word (w : Nat) := Fin (2^w)
abbrev Cell (w : Nat) := List (Word w)
def enc (w : Nat) (x : Nat) : Cell w :=
 if h : 1 < 2^w ∧ 0 < x then
   ⟨x % (2^w), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :: enc w (x / 2^w)
 else []
termination_by x
decreasing_by exact Nat.div_lt_self h.2 h.1
def val {w} : Cell w → Nat
 | [] => 0
 | x::xs => x.val + 2^w * val xs
theorem unpack {w} (hw : 1 < 2^w) (n) : val (enc w n) = n := by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   rw [enc]; split
   · rename_i h
     rw [val,ih _ (Nat.div_lt_self h.2 hw)]
     exact Nat.mod_add_div _ _
   · simp [val]; omega
theorem oneWord {w x} (hx : 0 < x) (h : x < 2^w) :
 enc w x = [⟨x,h⟩] := by
 rw [enc, dif_pos (by omega),Nat.div_eq_of_lt h,enc, dif_neg (by omega)]
 simp [Nat.mod_eq_of_lt h]
theorem radix (u : Budget) : 1 < 2^u.w :=
 Nat.one_lt_two_pow (by have := u.word;omega)
abbrev Regs (w : Nat) := Nat → Cell w
def packV (w) (v : Vec) : Regs w := fun i => enc w (v i)
def readV {w} (v : Regs w) : Vec := fun i => val (v i)
theorem vector {w} (hw : 1 < 2^w) (v) : readV (packV w v) = v :=
 funext fun i => unpack hw (v i)
structure Bank (w : Nat) where
  keys : LKey → Option (Cell w × Regs w × Cell w)
  bindings : BKey → Option (Cell w × Cell w × Cell w)
  first : CKey → Option (Regs w)
  used : LKey → Msg → Bool
  mat : Nat → Regs w

def keyRow (w) (r : Roster) := (enc w r.Q,packV w r.v,enc w r.alpha)
def bindRow (w) (r : Record) := (enc w r.R,enc w r.b,enc w r.c)
def store (w) (l : Ledger) : Bank w :=
 ⟨fun k => (l.lists k).map (keyRow w),fun k => (l.bindings k).map (bindRow w),
  fun k => (l.first k).map (packV w),l.sent,fun i => packV w (l.F i)⟩

def load {w} (b : Bank w) : Ledger :=
 ⟨fun k => (b.keys k).map (fun (q,v,a) => ⟨val q,readV v,val a⟩),
  fun k => (b.bindings k).map (fun (x,y,z) => ⟨val x,val y,val z⟩),
  fun k => (b.first k).map readV,b.used,fun i => readV (b.mat i)⟩

theorem loadStore {w} (h : 1 < 2^w) (l : Ledger) : load (store w l) = l := by
 cases l with
 | mk ks bs fs ds mat =>
   simp only [load,store]
   congr 1
   · funext k; cases ks k <;> simp [keyRow,unpack h,vector h]
   · funext k; cases bs k <;> simp [bindRow,unpack h]
   · funext k; cases fs k <;> simp [vector h]
   · funext i; exact vector h _

theorem stable {α β γ} [DecidableEq α] (f : β → γ) (m : α → β) (k : α) (x) :
 (fun j => f (put m k x j)) = put (fun j => f (m j)) k (f x) := by
 funext j; by_cases h : j=k <;> simp [put,h]

def packList (w) (l : List Nat) := l.map (enc w)
theorem readList {w} (hw : 1 < 2^w) (l : List Nat) :
 (packList w l).map val = l := by
 induction l <;> simp_all [packList,unpack hw]
end Audit.Exact
