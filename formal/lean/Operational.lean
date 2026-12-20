import Bound
namespace Audit
open Plan
set_option maxHeartbeats 3000000

-- Online resource semantics. An event supplies control outcomes only;
-- its effects on resource counters are computed, not supplied.
structure Event where
 tag : Tag
 len : Nat
 stream : Nat
 members : Nat
 freshBinding : Bool

def addsList (a : Tag) := (transition {} a 0 0).lists
def addsBind (a : Tag) := (transition {} a 0 0).binds
def delta (a : Event) : Work :=
 ⟨transition {} a.tag a.len a.stream, a.members, a.freshBinding.toNat⟩
def advance (e : Work) (a : Event) : Work :=
 ⟨transition e.x a.tag a.len a.stream, e.keys+a.members,
    e.nested+a.freshBinding.toNat⟩
structure Enabled (u : Budget) (e : Work) (a : Event) : Prop where
 active : e.x.out = 0
 charged : 1 ≤ a.len
 framed : a.stream ≤ a.len
 slot : consumes a.tag = true → e.x.live > 0
 member : a.members ≤ addsList a.tag * u.N
 miss : a.freshBinding.toNat ≤ addsBind a.tag

structure Reach (u : Budget) (e : Work) : Prop where
 tr : Trace e.x
 keys : Members u.N e.x.lists e.keys
 nested : Members 1 e.x.binds e.nested

def zero : Work := ⟨{},0,0⟩
theorem beginReach (u) : Reach u zero := ⟨.init,.zero,.zero⟩

theorem moreMembers {N i m x j k : Nat} (h : Members N i m)
 (hj : j = i+x) (hx : x ≤ 1) (hk : k ≤ x*N) : Members N j (m+k) := by
 subst j
 cases x with
 | zero =>
    simp only [Nat.zero_mul] at hk
    have he : k = 0 := by omega
    simpa [he] using h
 | succ y =>
    have he : y = 0 := by omega
    subst y
    change k ≤ 1*N at hk; rw [Nat.one_mul] at hk
    exact Members.miss k h hk

theorem grow {u e a} (r : Reach u e) (h : Enabled u e a) :
 Reach u (advance e a) := by
 refine ⟨Trace.push a.tag _ _ r.tr h.active h.charged h.framed h.slot,?_,?_⟩
 · apply moreMembers r.keys _ _ h.member
   · cases ht : a.tag <;> simp [advance,ht,transition,addsList]
   · cases a.tag <;> decide
 · apply moreMembers r.nested _ _ (show a.freshBinding.toNat ≤ addsBind a.tag*1 by simpa using h.miss)
   · cases ht : a.tag <;> simp [advance,ht,transition,addsBind]
   · cases a.tag <;> decide

def charges (u : Budget) (e : Work) :=
 driver e.x.q u.d ;; intern e.x.q e.x.stream ;;
 lists e.x.lists e.keys u.p ;; loop e.weights (row 44 47) ;;
 loop e.chals (row 62 65) ;; bindings e.x.binds u.p ;; trie e.paths u.w

-- A local block can terminate at any subtrace. The upper envelope
-- charges the full applicable handler footprints even after rejection.
inductive Online (u : Budget) : Work → Nat → Nat → Prop where
 | start {c} : Online u zero c c
 | event {e a i j k} : Online u e i j → Enabled u e a →
     Run (charges u (delta a)) j k → Online u (advance e a) i k

theorem additive (u e a) :
 wc (charges u (advance e a)) = wc (charges u e) + wc (charges u (delta a)) := by
 cases ht : a.tag <;>
   simp only [charges,driver,intern,lists,bindings,trie,Work.paths,Work.weights,
    Work.chals,advance,delta,ht,transition,wc,Nat.add_mul,Nat.mul_add,Nat.zero_mul,
    Nat.mul_zero,Nat.one_mul,Nat.mul_one] <;> omega

theorem account {u e i k} (h : Online u e i k) :
 Reach u e ∧ k ≤ i+wc (charges u e) := by
 induction h with
 | start => exact ⟨beginReach _,by omega⟩
 | @event e a i j k _ en hr ih =>
   refine ⟨grow ih.1 en,?_⟩
   rw [additive]
   have h0 := ih.2
   have h1 := sound hr
   omega

theorem combine (u e) :
 wc (body u e) = wc (init u.d) + wc (charges u e) + wc (solve u.p) := by
 simp only [body,charges,wc,Nat.add_assoc]
end Audit
