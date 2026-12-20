import WordStore
namespace Audit.Exact
open Concrete
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

def aggregate (t : Tape) (ps : List Point) : Roster :=
 let h := t.digest (names ps)
 if eligible t ps then
   ps.zipIdx.foldl (fun (a : Roster) (P,i) =>
     let u := if i = 1 then 1 else t.weight h P.x % t.n
     let own := P.x == t.Y 1
     let v := if own then unit 1 else P.v
     ⟨t.add a.Q (t.mul u P.x),fun j => (a.v j + u*v j)%t.n,
       if own then u else a.alpha⟩) ⟨0,fun _ => 0,0⟩
 else ⟨0,fun _ => 0,0⟩

def lookupList {w} (t : Tape) (b : Bank w) (ps : List Point) : Bank w × Roster × Nat :=
 let k := names ps
 match (load b).lists k with
 | some r => (b,r,0)
 | none =>
   let r := aggregate t ps
   ({b with keys := put b.keys k (some (keyRow w r))},r,ps.length)

def lift3 {a b} (w : Nat) (p : Ledger × a × b) := (store w p.1,p.2)

theorem listOK {w} (h : 1 < 2^w) (t l ps) :
 lookupList t (store w l) ps = lift3 w (roster t l ps) := by
 unfold lookupList roster
 rw [loadStore h]
 dsimp only
 cases he : l.lists (names ps) with
 | some r => rfl
 | none =>
   simp only [lift3,store,stable]
   rfl

def lookupC {w} (t : Tape) (b : Bank w) (R : Point) (Q : Nat) (m : Msg) :
 Bank w × Nat × Vec :=
 let k := (R.x,Q,m)
 let c := t.challenge k
 match (load b).first k with
 | some v => (b,c,v)
 | none => ({b with first := put b.first k (some (packV w R.v))},c,R.v)

theorem chalOK {w} (h : 1 < 2^w) (t l R Q m) :
 lookupC t (store w l) R Q m = lift3 w (challenge t l R Q m) := by
 unfold lookupC challenge
 rw [loadStore h]; dsimp only
 cases l.first (R.x,Q,m) with
 | some v => rfl
 | none => simp only [lift3,store,stable]; rfl

def lookupB {w} (t : Tape) (b : Bank w) (U V : Point) (Q : Nat) (m : Msg) :
 Bank w × Record × Bool :=
 let k := (U.x,V.x,Q,m)
 match (load b).bindings k with
 | some z => (b,z,false)
 | none =>
   let a := t.binding k % t.n
   let R : Point := ⟨t.add U.x (t.mul a V.x),fun j => (U.v j+a*V.v j)%t.n⟩
   let (b',c,_) := lookupC t b R Q m
   let z : Record := ⟨R.x,a,c⟩
   ({b' with bindings := put b'.bindings k (some (bindRow w z))},z,true)

theorem bindOK {w} (h : 1 < 2^w) (t l U V Q m) :
 lookupB t (store w l) U V Q m = lift3 w (binding t l U V Q m) := by
 unfold lookupB binding
 rw [loadStore h]; dsimp only
 cases l.bindings (U.x,V.x,Q,m) with
 | some v => rfl
 | none =>
   simp only [chalOK h,lift3]
   simp only [store,stable]
   rfl

def writeRow {w} (b : Bank w) (r : Nat) (v : Vec) :=
 {b with mat := put b.mat r (packV w v)}
def mark {w} (b : Bank w) (k : LKey) (m : Msg) :=
 {b with used := put b.used k (put (b.used k) m true)}
theorem rowOK (w l r v) : writeRow (store w l) r v =
 store w {l with F := put l.F r v} := by
 simp only [writeRow,store,stable]
theorem markOK (w l k m) : mark (store w l) k m =
 store w {l with sent := put l.sent k (put (l.sent k) m true)} := rfl
#print axioms bindOK
end Audit.Exact
