import Handlers
namespace Audit.Exact
open Concrete
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

inductive PC where
 | fetch | rank | reject
 deriving DecidableEq
-- The two intermediate phases carry the actual request and write-back bus.
structure Frame (u : Budget) where
 pc : PC
 next : Cell u.w
 shares : Cell u.w
 slots : List (Cell u.w)
 bank : Bank u.w
 replies : List (Reply u.w)
 transferred : Nat
 charge : Nat

def pcOf (s : DriverState) :=
 if s.count.x.out = 0 then PC.fetch else if s.win then PC.rank else PC.reject

def encode (u : Budget) (s : DriverState) : Frame u :=
 ⟨pcOf s,enc u.w s.count.x.starts,enc u.w s.count.x.delivered,
  packList u.w s.live,store u.w s.db,s.answers.map (send u.w),
  s.count.x.words,s.ticks⟩

def entry (u : Budget) : Frame u :=
 ⟨.fetch,[],[],[],⟨fun _ => none,fun _ => none,fun _ => none,
    fun _ _ => false,fun _ _ => []⟩,[],0,0⟩

theorem entryOK (u) : entry u = encode u {} := by
 have hz : enc u.w 0 = [] := by rw [enc,dif_neg (by omega)]
 simp [encode,entry,zero,pcOf,packList,store,packV,hz]
 funext i j; exact hz.symm

def target : Tag → PC
 | .outWin => .rank
 | .outFail | .outEarly => .reject
 | _ => .fetch

def writeback {u} (f : Frame u) (i : Input u) (b : Bus u.w) : Frame u :=
 let k := val f.next
 let next := if b.tag == .start then enc u.w (k+1) else f.next
 let r := if b.tag == .share then enc u.w (val f.shares+1) else f.shares
 let slots := if b.tag == .start then next :: f.slots else
   if consumes b.tag then packList u.w ((f.slots.map val).erase i.arg.k) else f.slots
 let m := framed i.port i.arg
 let length := m + overheadWords i + 1
 let cost := driverFee u.d b.tag + internFee u.w m +
              handlerFee u.p u.w b.members b.fresh b.tag
 ⟨target b.tag,next,r,slots,b.heap,b.reply :: f.replies,
   f.transferred+length,f.charge+cost⟩

theorem writeOK {u} (s : DriverState) (i : Input u) (z : Result)
 (hs : s.count.x.out = 0) :
 writeback (encode u s) i (image u.w z) = encode u (update s i z) := by
 cases z with
 | mk tag db ans keys nested =>
   cases tag <;>
    simp [writeback,encode,image,update,mutate,unpack (radix u),readList (radix u),
      pcOf,advance,transition,event,hs,consumes,target,requestFee] <;> rfl

inductive Control (u : Budget) where
 | ready (f : Frame u)
 | handle (f : Frame u) (i : Input u)
 | commit (f : Frame u) (i : Input u) (b : Bus u.w)

def fetch {u} (f : Frame u) (i : Input u) : Control u :=
 if f.pc = .fetch then .handle f i else .ready f

def pulse {u} (t : Tape) : Control u → Control u
 | .handle f i => .commit f i (issue t f.bank f.slots f.next f.shares i.port i.arg)
 | .commit f i b => .ready (writeback f i b)
 | .ready f => .ready f

def cycle {u} (t : Tape) (f : Frame u) (i : Input u) : Frame u :=
 match fetch f i with
 | .ready g => g
 | c => match pulse t (pulse t c) with
   | .ready g => g
   | .commit g _ _ | .handle g _ => g

theorem active {u} (s : DriverState) (t : Tape) (i : Input u)
 (h : s.count.x.out = 0) :
 fetch (encode u s) i = .handle (encode u s) i ∧
 pulse t (fetch (encode u s) i) =
 .commit (encode u s) i (image u.w (answer t s i)) ∧
 pulse t (pulse t (fetch (encode u s) i)) =
 .ready (encode u (stepRequest t s i)) := by
 have hf : fetch (encode u s) i = .handle (encode u s) i := by
   simp [fetch,encode,pcOf,h]
 have he : pulse t (fetch (encode u s) i) =
     .commit (encode u s) i (image u.w (answer t s i)) := by
   rw [hf]
   simp only [pulse,encode,issueOK,answer]
 refine ⟨hf,he,?_⟩
 rw [he,pulse,writeOK s i _ h]
 simp [stepRequest,h]

theorem cycleOK {u} (s : DriverState) (t : Tape) (i : Input u) :
 cycle t (encode u s) i = encode u (stepRequest t s i) := by
 by_cases h : s.count.x.out = 0
 · obtain ⟨ha,_,hc⟩ := active s t i h
   rw [ha] at hc
   unfold cycle
   rw [ha]
   simp only [hc]
 · have hn : (encode u s).pc ≠ .fetch := by
     simp [encode,pcOf,h]; split <;> decide
   simp [cycle,fetch,hn,stepRequest,h]

def drive {u} (t : Tape) (xs : List (Input u)) :=
 xs.foldl (cycle t) (entry u)
theorem prefixOK {u} (t : Tape) (xs : List (Input u)) (s : DriverState) :
 xs.foldl (cycle t) (encode u s) = encode u (xs.foldl (stepRequest t) s) := by
 induction xs generalizing s with
 | nil => rfl
 | cons i xs ih => rw [List.foldl_cons,List.foldl_cons,cycleOK,ih]
theorem driveOK {u} (t : Tape) (xs : List (Input u)) :
 drive t xs = encode u (process t xs) := by
 rw [drive,entryOK,prefixOK]; rfl
#print axioms driveOK
end Audit.Exact
