import ReplayCoverage
import Main
namespace Audit.Concrete.Tests
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
-- Tiny deterministic example for functional regression, no security claim.
def u : Budget := ⟨1,500,2,2,2,2,2,1056,by decide,by decide⟩
def t : Tape := ⟨7,1,fun x y => (x+y)%7, fun x y => (x*y)%7,
 fun x => x^5%7,id,id,fun _ => 4,fun _ _ => 1,fun _ => 1,fun _ => 1⟩
def a : Packet u :=
 { ps := [⟨1,unit 1⟩,⟨2,fun j => if j=0 then 2 else 0⟩], size := by decide,
   m := [1], U := ⟨1,unit 0⟩, V := ⟨2,fun j => if j=0 then 2 else 0⟩,
   Q := 3, k := 1, sig := 4 }
def q (p : Port) (arg : Packet u := a) : Input u := ⟨p,arg,0⟩
def trial (qs : List (Input u)) : Path u := ⟨t,qs,20⟩
def winner := trial [q .output]
def repeated := trial [q .start,q .finish,q .finish,q .output]
def cache := trial [q .bind,q .bind,q .chal,q .list,q .list,q .weight]
def early := trial [q .start,q .finish {a with U := ⟨0,unit 0⟩},q .finish]
def late := trial [q .start,q .finish {a with V := ⟨6,unit 0⟩}]
def pre : Path u := {winner with tape := {t with Y := fun _ => 0}}
def deficient := trial [q .output {a with U := ⟨1,fun j => if j=1 then 6 else
  if j=0 then 2 else 0⟩}]
example : (replay winner).win = true := by decide +kernel
example : (outcome winner).result = some [1,2,3] := by decide +kernel
example : (replay repeated).count.x.delivered = 1 ∧ (replay repeated).win = false := by decide +kernel
example : (replay cache).count.nested = 1 ∧ (replay cache).count.keys = 2 := by decide +kernel
example : (replay early).count.x.binds = 0 ∧ (replay early).live = [] := by decide +kernel
example : (replay late).count.nested = 1 ∧ (replay late).count.x.delivered = 0 := by decide +kernel
example : (replay pre).count.x.q = 0 := by decide +kernel
example : (replay deficient).win = true ∧ (outcome deficient).result = none := by decide +kernel
example : (replay (trial [q .output,q .start])).count.x.starts = 0 := by decide +kernel
example : transcriptCost winner ≤ winner.time + overhead u :=
 lemma7_concrete winner (by unfold accepted Budget.Fits; decide +kernel)

-- Check the twelve branch prefixes against the instruction listings.
example : driverFee 0 .start = paid 8 11 := by decide +kernel
example : driverFee 0 .dead = paid 8 13 := by decide +kernel
example : driverFee 0 .hashL = paid 8 17 := by decide +kernel
example : driverFee 0 .hashW = paid 8 18 := by decide +kernel
example : driverFee 0 .hashB = paid 8 20 := by decide +kernel
example : driverFee 0 .hashC = paid 8 22 := by decide +kernel
example : driverFee 0 .before = paid 8 26 := by decide +kernel
example : driverFee 0 .after = paid 8 28 := by decide +kernel
example : driverFee 0 .share = paid 8 32 := by decide +kernel
example : driverFee 0 .outEarly = paid 8 33 := by decide +kernel
example : driverFee 0 .outFail = paid 8 35 := by decide +kernel
example (d : Nat) : driverFee d .outWin = paid 8 36 + 2*paid 37 37 + d*(2*paid 37 37 + paid 38 38) + paid 39 39 := by simp [driverFee]
-- Executable regression tests of the target. No proof uses these checks.
open Audit.Exact
#guard decodeOutput winner == some [1,2,3]
#guard decide ((boot repeated).pc = .reject) && (boot repeated).slots.isEmpty
#guard val (boot repeated).shares == 1
#guard ((boot late).bank.first (0,3,[1])).isSome
#guard (boot pre).replies.isEmpty
#guard (decodeOutput deficient).isNone
-- Kernel-checked consequences, in addition to the direct runtime tests.
example : decodeOutput winner = some [1,2,3] := by
 rw [dataOK]; decide +kernel
example : val (boot repeated).shares = 1 := by
 rw [bootOK]; simp only [encode,unpack (radix u)]; decide +kernel
example : decodeOutput deficient = none := by
 rw [dataOK]; decide +kernel

-- Exercise the proof on a winning trace, including the two added rows.
open Audit.Finite
private theorem smallField : Rows.Field t u.d := by
  constructor
  · decide
  · intro x hx ne
    change x < 7 at hx
    have e : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro j _ h
    change j ≤ 3 at h
    change j < 7
    omega

example : Extracts winner := by
  apply Rows.certificate (ok := by unfold accepted Budget.Fits; decide +kernel)
  refine ⟨smallField,?_,?_⟩
  · intro i p l
    change i ≤ 1 at l
    obtain rfl : i = 1 := by omega
    constructor
    · unfold Rows.Valid; decide +kernel
    · intro j hj lj
      change j ≤ 4 at lj
      have e : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases e with rfl|rfl|rfl|rfl <;> decide +kernel
  · refine ⟨1,by decide,by decide,?_⟩
    decide +kernel

example : ¬ Rows.Inputs deficient (by unfold accepted Budget.Fits; decide +kernel) := by
  intro h
  have fail : (scan deficient.tape ((replay deficient).count.x.delivered+1)
      (replay deficient).db.F u.d).h ≠ (replay deficient).count.x.delivered+1 := by
    decide +kernel
  exact fail (Rows.firstHeight deficient h)

-- The first pivot requires a swap. The second pivot clears a nonzero
-- coefficient above it, and the right hand side must change with it.
private def swapRows : Matrix := fun i j =>
  if i = 1 then (if j = 1 then 0 else if j = 2 then 2 else 4)
  else (if j = 1 then 3 else if j = 2 then 1 else 5)

example : (scan t 2 swapRows 2).h = 2 ∧
    (scan t 2 swapRows 2).A 1 3 = 1 ∧ (scan t 2 swapRows 2).A 2 3 = 2 := by
  decide +kernel

-- A pivot between two gaps. The deliberately noncanonical right hand
-- side is outside the rank theorem's coefficient block.
private def middle : DriverState :=
  {db := {F := fun _ c => if c = 4 then 99 else unit 2 c}}

example : (scan t 1 middle.db.F u.d).missing = [3,1] := by decide +kernel

example : (scan t u.d (complete u t middle (scan t 1 middle.db.F u.d).missing) u.d).h = u.d := by
  apply Rows.secondFull (u := u) middle ⟨smallField.one,smallField.inv⟩
  · intro _ _ _ c _ lc
    change c ≤ 3 at lc
    change (if c = 4 then 99 else unit 2 c) < 7
    simp only [if_neg (show c ≠ 4 by omega),unit]
    split <;> decide
  · decide +kernel

-- A real delivery, a redundant finish and a win on a distinct message.
private def finalRequest := q .output {a with m := [1,1]}
private def history := [q .start,q .finish,q .finish]
private def deliveredWin := trial (history ++ [finalRequest])
private theorem withinWin : accepted deliveredWin := by
  unfold accepted Budget.Fits; decide +kernel

example : (replay deliveredWin).win = true ∧
    (Rows.replayPorts deliveredWin withinWin).key 1 = 2 := by decide +kernel

private theorem covered : Rows.Coverage deliveredWin withinWin smallField.one := by
  intro _
  let l : Challenge.Registered := ⟨(roster t {} a.ps).2.1, [unit 1,fun j => if j=0 then 2 else 0]⟩
  refine ⟨history,[],finalRequest,l,0,1,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | rfl | decide +kernel

private theorem noMatch : ¬ ∃ j, matchesAt (2^256) (Challenge.log deliveredWin) j := by
  rintro ⟨j,z,h,e⟩
  have all : (Challenge.log deliveredWin).all (fun a => a.raw % 2^256 != a.target) := by
    decide +kernel
  have miss := List.all_eq_true.mp all z (List.mem_of_getElem? h)
  simp [e] at miss

example : Extracts deliveredWin := by
  apply Rows.checkedCertificate deliveredWin (ok := withinWin) (by intro key; change 1 % 2^256 < 7; decide) noMatch
  refine ⟨smallField,?_,covered⟩
  intro i pi li
  change i ≤ 2 at li
  have e : i = 1 ∨ i = 2 := by omega
  rcases e with rfl|rfl <;> constructor
  all_goals try (unfold Rows.Valid; decide +kernel)
  all_goals
    intro c pc lc
    change c ≤ 4 at lc
    have h : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

-- Session numbers and delivery positions differ when finishes reorder.
private def two : Budget := {u with s := 2}
private def pkt (k : Nat) : Packet two := {a with k := k}
private def reordered : Path two :=
  ⟨t,[⟨.start,pkt 1,0⟩,⟨.start,pkt 2,0⟩,⟨.finish,pkt 2,0⟩,
      ⟨.finish,pkt 2,0⟩,⟨.finish,pkt 1,0⟩],20⟩
private theorem fitsTwo : accepted reordered := by
  unfold accepted Budget.Fits; decide +kernel
example : (replay reordered).count.x.delivered = 2 ∧
    (Rows.replayPorts reordered fitsTwo).key 1 = 4 ∧
    (Rows.replayPorts reordered fitsTwo).key 2 = 2 := by decide +kernel

set_option exponentiation.threshold 600
-- Derive all original equations from typed inputs on a real replay.
private def secret7 : Secrets t := ⟨id,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
private theorem group7 : Rows.GroupLaws t u := ⟨smallField,rfl,rfl⟩
private theorem typedWin : Rows.Typed deliveredWin := by
  intro xs ys i part _
  have mem : i ∈ selected deliveredWin := by rw [part]; simp
  have actual : selected deliveredWin = [q .start,q .finish,q .finish,finalRequest] := rfl
  rw [actual] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;>
    simp [Rows.RepresentsInput,q,finalRequest,a,List.mem_cons,Rows.Represents] <;> decide +kernel

example : Rows.System t u.d 2 (replay deliveredWin).db.F :=
  Rows.original deliveredWin withinWin secret7 group7 typedWin (by decide +kernel)

private theorem misses (n : Nat) (xs : List Comparison)
    (all : xs.all (fun a => a.raw % n != a.target)) : ¬ ∃ j, matchesAt n xs j := by
  rintro ⟨j,z,h,e⟩
  have miss := List.all_eq_true.mp all z (List.mem_of_getElem? h)
  simp [e] at miss

private theorem freshLookup :
    let p := (Challenge.before deliveredWin history finalRequest).1
    ∃ l, Challenge.known p p.key.2.1 = some l ∧ Rows.RosterProof.Timely deliveredWin p l := by
  intro p
  let l : Challenge.Registered := ⟨(roster t {} a.ps).2.1, [unit 1,fun j => if j=0 then 2 else 0]⟩
  refine ⟨l,rfl,?_⟩
  intro j hj
  change j < 1 at hj
  obtain rfl : j = 0 := by omega
  intro _ needed
  have impossible : ¬ (Challenge.inK l 2 = true ∨ p.nonce 2 ≠ 0) := by decide +kernel
  exact False.elim (impossible needed)

example :
    let p := (Challenge.before deliveredWin history finalRequest).1
    ∃ l, Challenge.known p p.key.2.1 = some l ∧
      Rows.Sessions.KeyGuard deliveredWin l ∧
      ∀ j < u.s, Rows.Sessions.MatchAt deliveredWin p l j := by
  obtain ⟨l,known,timely⟩ := freshLookup
  have ar : Rows.Arithmetic t := ⟨smallField.one,smallField.inv⟩
  obtain ⟨each,snap⟩ := Rows.RosterProof.materialize deliveredWin ar
    (misses _ _ (by decide +kernel)) history [] finalRequest rfl rfl _ rfl l known timely
  exact ⟨l,known,Rows.RosterProof.guard _ ar (misses _ _ (by decide +kernel))
    (misses _ _ (by decide +kernel)) l snap,each⟩

-- A nonempty lookup. The output nonce has both coefficients of
-- session 1, so the final comparison needs the earlier binding.
private def activeRequest := q .output {a with m := [1,1],sig := 2, U := ⟨6,fun j => if j = 1 ∨ j = 2 ∨ j = 3 then 1 else 0⟩}
private def activeWin := trial (history ++ [activeRequest])
private def activeCut := (Challenge.before activeWin history activeRequest).1
private def registered : Challenge.Registered :=
  ⟨(roster t {} a.ps).2.1, [unit 1,fun j => if j=0 then 2 else 0]⟩

private theorem activeTimely : Rows.RosterProof.Timely activeWin activeCut registered := by
  intro j hj
  change j < 1 at hj
  obtain rfl : j = 0 := by omega
  intro _ _
  let w : Challenge.Prior := ⟨(3,3,[1]),1,1⟩
  refine ⟨?_,w,?_,?_,registered,?_,?_,?_⟩
  · unfold Rows.Anchor
    rw [if_neg (by decide +kernel)]
    decide +kernel
  · exact List.mem_cons_self
  · decide +kernel
  · rfl
  · decide +kernel
  · intro h
    exact False.elim ((by decide +kernel : ¬ Challenge.inK registered 2) h)

example : (replay activeWin).win = true ∧
    Challenge.coefficients activeCut registered u.s = some (0,1) := by decide +kernel

example : Rows.Sessions.KeyGuard activeWin registered ∧
    ∀ j < u.s, Rows.Sessions.MatchAt activeWin activeCut registered j := by
  have ar : Rows.Arithmetic t := ⟨smallField.one,smallField.inv⟩
  obtain ⟨each,snap⟩ := Rows.RosterProof.materialize activeWin ar
    (misses _ _ (by decide +kernel)) history [] activeRequest rfl rfl activeCut rfl
    registered rfl activeTimely
  exact ⟨Rows.RosterProof.guard _ ar (misses _ _ (by decide +kernel))
    (misses _ _ (by decide +kernel)) registered snap,each⟩

private theorem activeFits : accepted activeWin := by
  unfold accepted Budget.Fits; decide +kernel

private theorem activeOut (key : CKey) (r : Roster)
    (out : Rows.Sessions.Output activeWin key r) :
    key = (6,3,[1,1]) ∧ r = registered.l := by
  obtain ⟨xs,ys,i,part,live,tag,hr,hk⟩ := out
  change [q .start,q .finish,q .finish,activeRequest] = xs ++ i::ys at part
  cases xs with
  | nil => cases part; contradiction
  | cons a xs =>
    cases xs with
    | nil => cases part; contradiction
    | cons b xs =>
      cases xs with
      | nil => cases part; contradiction
      | cons c xs =>
        cases xs with
        | nil =>
          cases part
          subst r key
          exact ⟨rfl,rfl⟩
        | cons d xs => simp at part

-- Membership and distinct names alone do not guarantee first-key validity.
private def zeroFirst := q .list {a with
  ps := [⟨0,fun _ => 0⟩,⟨1,unit 1⟩], size := by decide}

example : eligible t zeroFirst.arg.ps = true ∧ (names zeroFirst.arg.ps).Nodup ∧
    ¬ Rows.RosterProof.FirstKey (trial [zeroFirst]) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro keys
  obtain ⟨p,ps,eq,h⟩ := keys [] [] zeroFirst rfl rfl (by decide +kernel)
  change [⟨0,fun _ => 0⟩,⟨1,unit 1⟩] = p::ps at eq
  cases eq
  exact h rfl

private theorem activeKeys : Rows.RosterProof.FirstKey activeWin := by
  intro xs ys i _ part _ _
  have mem : i ∈ selected activeWin := by rw [part]; simp
  change i ∈ [q .start,q .finish,q .finish,activeRequest] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;>
    exact ⟨⟨1,unit 1⟩,[⟨2,fun j => if j=0 then 2 else 0⟩],rfl,by decide +kernel⟩

private theorem activeOrder : Rows.Sessions.Order activeWin activeCut registered := by
  intro j hj
  change j < 1 at hj
  obtain rfl : j = 0 := by omega
  intro _ _
  constructor
  · unfold Rows.Anchor
    rw [if_neg (by decide +kernel)]
    decide +kernel
  intro w r del
  obtain ⟨xs,ys,i,part,_,tag,_,rfl,rfl⟩ := del
  change [q .start,q .finish,q .finish,activeRequest] = xs ++ i::ys at part
  cases xs with
  | nil => cases part; contradiction
  | cons a xs =>
    cases xs with
    | nil =>
      cases part
      refine ⟨List.mem_cons_self,by decide +kernel,by decide +kernel,?_⟩
      intro h
      exact False.elim ((by decide +kernel : ¬ Challenge.inK registered 2) h)
    | cons b xs =>
      cases xs with
      | nil => cases part; contradiction
      | cons c xs =>
        cases xs with
        | nil => cases part; contradiction
        | cons d xs => simp at part

private theorem activeTiming : Rows.Sessions.Timing activeWin activeFits smallField.one := by
  intro _ xs ys i r _ _ part live fresh out _ l known _
  obtain ⟨key,rfl⟩ := activeOut _ _ out
  change [q .start,q .finish,q .finish,activeRequest] = xs ++ i::ys at part
  cases xs with
  | nil => cases part; contradiction
  | cons a xs =>
    cases xs with
    | nil => cases part; have h := congrArg Prod.fst key; exact False.elim ((by decide : (3 : Nat) ≠ 6) h)
    | cons b xs =>
      cases xs with
      | nil => cases part; contradiction
      | cons c xs =>
        cases xs with
        | nil =>
          cases part
          obtain rfl := Option.some.inj (show some registered = some l from known)
          exact activeOrder
        | cons d xs => simp at part

private theorem activeTyped : Rows.Typed activeWin := by
  intro xs ys i part _
  have mem : i ∈ selected activeWin := by rw [part]; simp
  change i ∈ [q .start,q .finish,q .finish,activeRequest] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;>
    simp [Rows.RepresentsInput,q,activeRequest,a,List.mem_cons,Rows.Represents] <;> decide +kernel

example : Extracts activeWin := by
  have win : (replay activeWin).win = true := by decide +kernel
  have ar : Rows.Arithmetic t := ⟨smallField.one,smallField.inv⟩
  apply Rows.checkedCertificate activeWin (ok := activeFits)
    (by intro key; change 1 % 2^256 < 7; decide) (misses _ _ (by decide +kernel))
  refine ⟨smallField,Rows.original _ activeFits secret7 group7 activeTyped win,?_⟩
  exact Rows.Sessions.coverage activeWin activeFits ar
    (by intro key; change 1 < 2^256; decide)
    (misses _ _ (by decide +kernel)) (misses _ _ (by decide +kernel))
    (misses _ _ (by decide +kernel)) win
    (Rows.Sessions.atReadOfTiming _ activeFits secret7 group7 activeKeys
      (by intro key; change 1 < 2^256; decide) (by intro key; change 1 % 2^256 < 7; decide)
      (misses _ _ (by decide +kernel)) (misses _ _ (by decide +kernel))
      (misses _ _ (by decide +kernel)) activeTiming)

-- With zero first nonce coordinate the same delivered term cancels
-- the key coefficient at this challenge. The monitor must report it.
private def hitRequest := q .output {a with m := [1,1],sig := 1, U := ⟨5,fun j => if j = 2 ∨ j = 3 then 1 else 0⟩}
private def hitWin := trial (history ++ [hitRequest])
example : (replay hitWin).win = true ∧ matchesAt (2^256) (Challenge.log hitWin) 1 := by
  refine ⟨by decide +kernel,?_⟩
  exact ⟨⟨1,1,.challenge (5,3,[1,1])⟩,rfl,rfl⟩
end Audit.Concrete.Tests
