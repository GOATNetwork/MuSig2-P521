import Protocol
namespace Audit.Concrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def mutate (live : List Nat) (i k : Nat) (tag : Tag) :=
 if tag = .start then (i+1)::live else if consumes tag then live.erase k else live

def terminal : Tag → Bool
 | .outEarly | .outFail | .outWin => true
 | _ => false

def framed {u} (port : Port) (q : Packet u) : Nat :=
 match port with
 | .start | .weight => 0
 | .list => q.ps.length
 | .bind | .chal => q.m.length
 | .finish | .output => q.ps.length + q.m.length

-- extra is the count of non-streamed words beyond the header (including
-- the representations, other fields, and reply). Any larger framing works.
def event {u} (port : Port) (q : Packet u) (extra : Nat) (r : Result) : Event :=
 ⟨r.tag,framed port q+extra+1,framed port q,r.keys,r.nested⟩

def Consistent (u : Budget) (live : List Nat) (k : Nat) (z : Result) :=
 (consumes z.tag = true → k ∈ live) ∧ z.keys ≤ addsList z.tag * u.N ∧
 z.nested.toNat ≤ addsBind z.tag

theorem casesOK {u} (t s l a r b) (q : Packet u) :
 Consistent u l q.k (dispatch t s l a r b q) := by
 have h := Nat.le_trans (rosterSize t s q.ps) q.size
 cases b <;> simp only [dispatch,dispatchWith,oracleShare]
 all_goals
   repeat' first | split
 all_goals
   simp [Consistent,consumes,addsList,addsBind,transition] at *
   all_goals repeat' first | apply And.intro | assumption | exact Bool.toNat_le _ | omega

theorem onStep {u e t s l a r b} {q : Packet u} (extra : Nat)
 (h : e.x.out = 0) (hl : e.x.live = l.length) :
 Enabled u e (event b q extra (dispatch t s l a r b q)) := by
 obtain ⟨hm,hk,hb⟩ := casesOK t s l a r b q
 refine ⟨h,by simp [event],by simp [event];omega,?_,hk,hb⟩
 intro v
 rw [hl]
 exact List.length_pos_of_mem (hm v)

theorem liveStep {u e t s l a r b} {q : Packet u} (extra : Nat)
 (hl : e.x.live = l.length) :
 (advance e (event b q extra (dispatch t s l a r b q))).x.live =
 (mutate l a q.k (dispatch t s l a r b q).tag).length := by
 have hm := (casesOK t s l a r b q).1
 generalize (dispatch t s l a r b q) = z at *
 cases h : z.tag <;> simp [advance,event,transition,mutate,h,consumes,hl] at *
 all_goals exact (List.length_erase_of_mem hm).symm
end Audit.Concrete
