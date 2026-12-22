import FreshKey
namespace Audit.Finite.Rows.Sessions
open Audit.Concrete RosterProof RosterLog
variable {u : Budget}
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

-- The record that a fresh binding draw at this request enters in the
-- challenge history.
def drawn (t : Tape) (s : DriverState) (i : Input u) : Challenge.Prior :=
  let Q := Binding.aggregate t s i (answer t s i).tag
  let b := t.binding (i.arg.U.x,i.arg.V.x,Q,i.arg.m)%t.n
  let R := t.add i.arg.U.x (t.mul b i.arg.V.x)
  ⟨(R,Q,i.arg.m),b,t.challenge (R,Q,i.arg.m)⟩

theorem rosterBind (t s ps) : (roster t s ps).1.bindings = s.bindings := by
  simp only [roster]; split <;> rfl
theorem chalBind (t s R Q m) : (challenge t s R Q m).1.bindings = s.bindings := by
  simp only [challenge]; split <;> rfl
theorem chalValue (t s R Q m) : (challenge t s R Q m).2.1 = t.challenge (R.x,Q,m) := by
  simp only [challenge]; split <;> rfl

theorem bindingEntry (t : Tape) (s : Ledger) (U V : Point) (Q : Nat) (m : Msg)
    (key : BKey) (z : Record) (hit : (binding t s U V Q m).1.bindings key = some z) :
    s.bindings key = some z ∨ ((binding t s U V Q m).2.2 = true ∧ key = (U.x,V.x,Q,m) ∧
      z = ⟨t.add U.x (t.mul (t.binding (U.x,V.x,Q,m)%t.n) V.x),t.binding (U.x,V.x,Q,m)%t.n,
        t.challenge (t.add U.x (t.mul (t.binding (U.x,V.x,Q,m)%t.n) V.x),Q,m)⟩) := by
  cases e : s.bindings (U.x,V.x,Q,m) with
  | some old => left; simpa [binding,e] using hit
  | none =>
    simp only [binding,e,chalBind,chalValue] at hit ⊢
    by_cases k : key = (U.x,V.x,Q,m)
    · right
      subst k
      simp only [put,if_true] at hit
      exact ⟨trivial,rfl,(Option.some.inj hit).symm⟩
    · left; simpa [put,k] using hit

theorem bindingHit (t : Tape) (s : Ledger) (U V : Point) (Q : Nat) (m : Msg) :
    (binding t s U V Q m).1.bindings (U.x,V.x,Q,m) = some (binding t s U V Q m).2.1 := by
  cases e : s.bindings (U.x,V.x,Q,m) <;> simp [binding,e,put]

theorem answerBinding (t : Tape) (s : DriverState) (i : Input u) (key : BKey) (z : Record)
    (hit : (answer t s i).ledger.bindings key = some z) :
    s.db.bindings key = some z ∨ ((answer t s i).nested = true ∧
      key = (i.arg.U.x,i.arg.V.x,(drawn t s i).key.2.1,i.arg.m) ∧
      z = ⟨(drawn t s i).key.1,(drawn t s i).b,(drawn t s i).c⟩) := by
  revert hit
  simp only [drawn,Binding.aggregate,answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals try simp only [rosterBind,chalBind]
  all_goals intro hit
  all_goals first
    | exact Or.inl hit
    | (rename_i h; simp at h; done)
    | (rcases bindingEntry _ _ _ _ _ _ _ _ hit with a|b
       · exact Or.inl (by simpa only [rosterBind] using a)
       · exact Or.inr b)

theorem bindingOrigin (t : Tape) (xs : List (Input u)) (key : BKey) (z : Record)
    (hit : (process t xs).db.bindings key = some z) :
    ∃ (pre post : List (Input u)) (i : Input u),
      let s := process t pre
      xs = pre ++ i::post ∧ s.count.x.out = 0 ∧ (answer t s i).nested = true ∧
      key = (i.arg.U.x,i.arg.V.x,(drawn t s i).key.2.1,i.arg.m) ∧
      z = ⟨(drawn t s i).key.1,(drawn t s i).b,(drawn t s i).c⟩ := by
  obtain ⟨zs,rfl⟩ : ∃ zs, xs = zs.reverse := ⟨xs.reverse,by simp⟩
  induction zs with
  | nil => simp [process] at hit
  | cons i zs ih =>
    have sn : process t (zs.reverse ++ [i]) = stepRequest t (process t zs.reverse) i := by
      simp [process,List.foldl_append]
    rw [List.reverse_cons,sn] at hit
    rw [List.reverse_cons]
    have old (h : (process t zs.reverse).db.bindings key = some z) :
        ∃ (pre post : List (Input u)) (k : Input u), zs.reverse ++ [i] = pre ++ k::post ∧
          (process t pre).count.x.out = 0 ∧ (answer t (process t pre) k).nested = true ∧
          key = (k.arg.U.x,k.arg.V.x,(drawn t (process t pre) k).key.2.1,k.arg.m) ∧
          z = ⟨(drawn t (process t pre) k).key.1,(drawn t (process t pre) k).b,
            (drawn t (process t pre) k).c⟩ := by
      obtain ⟨pre,post,k,part,rest⟩ := ih h
      exact ⟨pre,post++[i],k,by rw [part,List.append_assoc]; rfl,rest⟩
    unfold stepRequest at hit
    split at hit
    · rename_i live
      rcases answerBinding t _ i key z hit with h|new
      · exact old h
      · exact ⟨zs.reverse,[],i,rfl,live,new⟩
    · exact old hit

theorem shareRecord (t : Tape) (s : DriverState) (i : Input u)
    (share : (answer t s i).tag = .share) :
    let w := sharePrior t s i
    (answer t s i).ledger.bindings (i.arg.U.x,i.arg.V.x,(shareRoster t s i).Q,i.arg.m) =
      some ⟨w.key.1,w.b,w.c⟩ ∧ w.key.2 = ((shareRoster t s i).Q,i.arg.m) := by
  revert share
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals intro e; try contradiction
  exact ⟨bindingHit _ _ _ _ _ _,rfl⟩

-- Each delivered share uses a binding that some live request drew fresh.
theorem deliveryOrigin (x : Path u) (j : Nat) (w : Challenge.Prior) (r : Roster)
    (del : Delivery x j w r) :
    ∃ (pre post : List (Input u)) (i : Input u),
      let s := process x.tape pre
      selected x = pre ++ i::post ∧ s.count.x.out = 0 ∧ (answer x.tape s i).nested = true ∧
      w = drawn x.tape s i := by
  obtain ⟨xs,ys,i,part,live,tag,_,hw,_⟩ := del
  obtain ⟨rec,key⟩ := shareRecord x.tape _ i tag
  rw [← hw] at rec key
  clear hw
  have sn : process x.tape (xs ++ [i]) = stepRequest x.tape (process x.tape xs) i := by
    simp [process,List.foldl_append]
  have rec' : (process x.tape (xs ++ [i])).db.bindings
      (i.arg.U.x,i.arg.V.x,(shareRoster x.tape (process x.tape xs) i).Q,i.arg.m) =
      some ⟨w.key.1,w.b,w.c⟩ := by rw [sn,stepRequest,if_pos live]; exact rec
  obtain ⟨pre,post,k,cut,running,nested,keyEq,eq⟩ := bindingOrigin x.tape (xs++[i]) _ _ rec'
  refine ⟨pre,post++ys,k,?_,running,nested,?_⟩
  · rw [part,show xs ++ i::ys = (xs++[i])++ys by simp,cut]; simp
  · obtain ⟨⟨R,Q,m⟩,b,c⟩ := w
    injection eq with e1 e2 e3
    simp only [Prod.mk.injEq] at key keyEq
    obtain ⟨kq,km⟩ := key
    obtain ⟨_,_,q2,m2⟩ := keyEq
    subst e1 e2 e3 kq km
    rw [q2,m2]
    rfl

theorem shareRow (t : Tape) (s : DriverState) (i : Input u)
    (share : (answer t s i).tag = .share) (c : Nat) (c1 : c ≠ 1) (ce : c ≠ 2*i.arg.k)
    (cp : c ≠ u.p) :
    (answer t s i).ledger.F (s.count.x.delivered+1) c =
      if c = 2*i.arg.k+1 then (sharePrior t s i).b else 0 := by
  revert share
  simp only [answer,dispatch,dispatchWith]
  cases i.port <;> simp only
  all_goals repeat' split
  all_goals intro e; try contradiction
  all_goals (rename_i h; first | (subst h; simp [put,sharePrior,c1,ce]; done) | simp [put,sharePrior,c1,ce,cp,h])

theorem slotRow (x : Path u) (k : Nat) (hk : k < count x) :
    ∃ w r, Delivery x (slot x k) w r ∧ r.alpha*w.c%x.tape.n = weight x (slot x k) ∧
      ∀ c, c ≠ 1 → c ≠ u.p → c ≠ 2*slot x k+2 →
        mat x (k+1) c = if c = 2*slot x k+3 then w.b else 0 := by
  obtain ⟨xs,ys,i,part,live,tag,ak,row⟩ :=
    originRow x.tape (selected x) (k+1) (by omega) hk
  have pos := ((annotation x.tape (selected x)).2.past (k+1) (by omega) hk).1
  have session : i.arg.k = slot x k+1 := by unfold slot; omega
  refine ⟨_,_,⟨xs,ys,i,part,live,tag,session,rfl,rfl⟩,?_,?_⟩
  · rw [delivered x k hk]
    exact (shareInfo _ _ _ tag).2.symm.trans (congrFun row.symm 1)
  · intro c c1 cp ce
    have h := shareRow x.tape _ i tag c c1 (by omega) cp
    rw [session] at h
    exact (congrFun row c).trans h

theorem assigned (x : Path u) (ok : accepted x) (one : 1 < x.tape.n)
    (j : Nat) (lj : j < u.s) (k0 : Nat) (hk0 : k0 < count x) (slotEq : slot x k0 = j) :
    terminalCoeff x ok one (2*j+3) (by omega) (by unfold Budget.d; omega) =
      (terminal x (2*j+3)%x.tape.n + terminal x (2*j+2)%x.tape.n*
        (x.tape.n-mat x (k0+1) (2*j+3)%x.tape.n)%x.tape.n)%x.tape.n := by
  have zero (k) (hk : k < count x) (ne : k ≠ k0) : mat x (k+1) (2*j+3) = 0 := by
    obtain ⟨w,r,_,_,row⟩ := slotRow x k hk
    have other : slot x k ≠ j := fun e => ne (slotInj x k k0 hk hk0 (e.trans slotEq.symm))
    rw [row _ (by omega) (by unfold Budget.p Budget.d; omega) (by omega),if_neg (by omega)]
  let p := replayPorts x ok
  suffices aux : ∀ k (le : k ≤ count x),
      (p.residue one (2*j+3) (by omega) (by unfold Budget.d; omega) k le).val (terminal x) =
        if k0 < k then (terminal x (2*j+3)%x.tape.n + terminal x (2*j+2)%x.tape.n*
          (x.tape.n-mat x (k0+1) (2*j+3)%x.tape.n)%x.tape.n)%x.tape.n
        else terminal x (2*j+3)%x.tape.n by
    have h := aux _ (Nat.le_refl _)
    rwa [if_pos hk0] at h
  intro k; induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    simp only [Ports.residue,Form.plus,Form.times,Form.coord,ih (by omega)]
    by_cases e : k = k0
    · subst e
      have key : p.key (k+1) = 2*j+2 := by rw [(keySlot x ok k hk).2,slotEq]
      rw [key,if_neg (by omega),if_pos (by omega)]
    · have z : (replay x).db.F (k+1) (2*j+3) = 0 := zero k hk e
      by_cases l : k0 < k
      · simp [z,l,show k0 < k+1 by omega]
      · simp [z,l,show ¬ k0 < k+1 by omega]

theorem slopeOfZero (x : Path u) (ok : accepted x) (one : 1 < x.tape.n)
    (j : Nat) (lj : j < u.s) (k0 : Nat) (hk0 : k0 < count x) (slotEq : slot x k0 = j)
    (zero : terminalCoeff x ok one (2*j+3) (by omega) (by unfold Budget.d; omega) = 0) :
    mat x (k0+1) (2*j+3)*terminal x (2*j+2)%x.tape.n = terminal x (2*j+3)%x.tape.n := by
  rw [assigned x ok one j lj k0 hk0 slotEq] at zero
  have h := conserve x.tape.n (terminal x (2*j+3)%x.tape.n) (mat x (k0+1) (2*j+3))
    (terminal x (2*j+2)) (Nat.lt_trans Nat.zero_lt_one one)
  rw [zero,Nat.zero_add,Nat.mod_mod] at h
  exact h

theorem nestedBind (t : Tape) (st : DriverState) (i : Input u)
    (fresh : (answer t st i).nested = true) : addsBind (answer t st i).tag = 1 := by
  have le : (answer t st i).nested.toNat ≤ addsBind (answer t st i).tag :=
    (casesOK t st.db st.live st.count.x.starts st.count.x.delivered i.port i.arg).2.2
  rw [fresh] at le
  cases e : (answer t st i).tag <;> simp [e,addsBind,transition,Bool.toNat] at le ⊢

theorem priorKeep (t : Tape) (xs ys : List (Input u)) (w : Challenge.Prior)
    (mem : w ∈ (Challenge.replayHistory t xs {} {}).prior) :
    w ∈ (Challenge.replayHistory t (xs++ys) {} {}).prior := by
  rw [Challenge.cut]
  generalize Challenge.replayHistory t xs {} {} = h at mem ⊢
  generalize xs.foldl (stepRequest t) {} = st
  induction ys generalizing st h with
  | nil => exact mem
  | cons i is ih =>
    simp only [Challenge.replayHistory]
    apply ih
    split
    · exact List.mem_append.mpr (.inr mem)
    · exact mem

theorem drawnPrior (t : Tape) (xs : List (Input u)) (i : Input u)
    (live : (process t xs).count.x.out = 0)
    (nested : (answer t (process t xs) i).nested = true) :
    drawn t (process t xs) i ∈ (Challenge.replayHistory t (xs++[i]) {} {}).prior := by
  have bind := nestedBind t _ i nested
  rw [Challenge.cut]
  simp only [Challenge.replayHistory]
  change _ ∈ (if (process t xs).count.x.out = 0 then _ else _ : Challenge.History).prior
  rw [if_pos live]
  unfold process at nested bind
  simp [Challenge.observe,Challenge.prepare,nested,bind,drawn,process]

theorem cutKey (x : Path u) (xs : List (Input u)) (i : Input u)
    (nested : (answer x.tape (process x.tape xs) i).nested = true) :
    (Challenge.before x xs i).1.key = (drawn x.tape (process x.tape xs) i).key := by
  have bind := nestedBind x.tape _ i nested
  simp [Challenge.before,Challenge.schedule,Challenge.prepare,nested,bind,drawn]

theorem cutPrior (x : Path u) (xs : List (Input u)) (i : Input u) :
    (Challenge.before x xs i).1.prior = (Challenge.replayHistory x.tape xs {} {}).prior := by
  simp only [Challenge.before,Challenge.schedule,Challenge.prepare]; split <;> rfl

theorem rowsObserve (t : Tape) (st : DriverState) (i : Input u) (z : Result)
    (h : Binding.Book) (r : Binding.Row) (m : r ∈ h.rows) :
    r ∈ (Binding.observe t st i z h).rows := by
  have reg : r ∈ (Binding.register t st i z.tag h).rows := by
    unfold Binding.register; split <;> exact m
  simp only [Binding.observe]
  split
  · unfold Binding.nested Binding.remember; dsimp only
    split
    · exact List.mem_cons_of_mem _ reg
    · exact reg
  · split
    · unfold Binding.remember
      split
      · exact List.mem_cons_of_mem _ reg
      · exact reg
    · exact reg

theorem rowsPersist (t : Tape) (xs : List (Input u)) (st : DriverState)
    (h : Binding.Book) (r : Binding.Row) (m : r ∈ h.rows) :
    r ∈ (Binding.replayBook t xs st h).rows := by
  induction xs generalizing st h with
  | nil => exact m
  | cons i is ih =>
    simp only [Binding.replayBook]
    apply ih
    split
    · exact rowsObserve _ _ _ _ _ _ m
    · exact m

theorem cutRow (t : Tape) (st : DriverState) (i : Input u) (h : Challenge.History)
    (g : Binding.Book)
    (active : (Challenge.schedule t st i h).2 = true) :
    let p := (Challenge.schedule t st i h).1
    (⟨p.key,p.nonce,t.challenge p.key⟩ : Binding.Row) ∈
      (Binding.observe t st i (answer t st i) g).rows := by
  intro p
  have first : (st.db.first p.key).isNone = true := (Bool.and_eq_true_iff.mp active).2
  have act := (Bool.and_eq_true_iff.mp active).1
  cases nested : (answer t st i).nested with
  | true =>
    have bind := nestedBind t _ i nested
    simp only [p,Challenge.schedule,Challenge.prepare,nested,bind,beq_self_eq_true,
      Bool.and_self,if_true] at first ⊢
    simp only [Binding.observe,nested,bind,beq_self_eq_true,Bool.and_self,if_true,
      Binding.nested,Binding.remember,first]
    exact List.mem_cons_self
  | false =>
    rw [nested,Bool.false_or] at act
    simp only [p,Challenge.schedule,Challenge.prepare,nested,Bool.false_and,
      Bool.false_eq_true,↓reduceIte] at first ⊢
    simp only [Binding.observe,nested,Bool.false_and,Bool.false_eq_true,↓reduceIte,
      eq_of_beq act,Binding.remember,first]
    exact List.mem_cons_self

theorem registerLists (t : Tape) (st : DriverState) (i : Input u) (tag : Tag)
    (g : Binding.Book) (h : Challenge.History)
    (e : g.lists = h.lists.map Challenge.Registered.l) :
    (Binding.register t st i tag g).lists =
      (Challenge.register t st i tag h).lists.map Challenge.Registered.l := by
  unfold Binding.register Challenge.register
  dsimp only
  split <;> simp [e]

theorem prepLists (t : Tape) (st : DriverState) (i : Input u) (z : Result)
    (h : Challenge.History) :
    (Challenge.prepare t st i z h).lists = (Challenge.register t st i z.tag h).lists := by
  unfold Challenge.prepare; dsimp only; split <;> rfl

theorem observeLists (t : Tape) (st : DriverState) (i : Input u) (z : Result)
    (g : Binding.Book) : (Binding.observe t st i z g).lists =
      (Binding.register t st i z.tag g).lists := by
  simp only [Binding.observe]
  split
  · unfold Binding.nested Binding.remember; dsimp only; split <;> rfl
  · split
    · unfold Binding.remember; split <;> rfl
    · rfl

theorem listsAligned (t : Tape) (xs : List (Input u)) (st : DriverState)
    (g : Binding.Book) (h : Challenge.History)
    (e : g.lists = h.lists.map Challenge.Registered.l) :
    (Binding.replayBook t xs st g).lists =
      (Challenge.replayHistory t xs st h).lists.map Challenge.Registered.l := by
  induction xs generalizing st g h with
  | nil => exact e
  | cons i is ih =>
    simp only [Binding.replayBook,Challenge.replayHistory]
    apply ih
    split
    · rw [observeLists]
      exact (registerLists t st i _ g h e).trans (congrArg _ (prepLists t st i _ h).symm)
    · exact e

theorem ratioHit {t : Tape} (ar : Arithmetic t) (num den B : Nat) (small : B < t.n)
    (nz : den%t.n ≠ 0) (eq : B*den%t.n = num%t.n) : Binding.ratio t num den = some B := by
  have pos := Nat.lt_trans Nat.zero_lt_one ar.one
  have inv := ar.inv _ (Nat.mod_lt den pos) nz
  unfold Binding.ratio
  rw [if_neg nz,← Nat.mod_mul_mod,← eq,Nat.mod_mul_mod,Nat.mul_assoc,← Nat.mul_mod_mod,
    ← Nat.mod_mul_mod den,inv,Nat.mul_one,Nat.mod_eq_of_lt small]

theorem seenLater (x : Path u) (nr : NoReuse x) (xs ys zs : List (Input u))
    (part : selected x = xs ++ ys ++ zs) (Q : Nat) (seen : Q ∈ (book x.tape xs).keys) :
    Q ∈ (book x.tape (xs++ys)).keys := by
  induction ys generalizing xs with
  | nil => simpa using seen
  | cons i ys ih =>
    have step : Q ∈ (book x.tape (xs++[i])).keys := by
      rw [RosterProof.snoc]
      split
      · rename_i live
        exact (frozen _ _ _ _ (nr xs (ys++zs) i (by simp [part]) live) Q seen).1
      · exact seen
    have all := ih (xs++[i]) (by simp [part]) step
    rwa [List.append_assoc,List.singleton_append] at all

theorem cutSeen (x : Path u) (xs : List (Input u)) (i : Input u)
    (live : (process x.tape xs).count.x.out = 0)
    (active : (Challenge.before x xs i).2 = true) :
    (Challenge.before x xs i).1.key.2.1 ∈ (book x.tape (xs++[i])).keys := by
  let s := process x.tape xs
  let z := answer x.tape s i
  have act : (z.nested || Binding.direct z.tag == 1) = true :=
    (Bool.and_eq_true_iff.mp active).1
  have key : (Challenge.before x xs i).1.key.2.1 = Binding.aggregate x.tape s i z.tag := by
    simp only [Challenge.before,Challenge.schedule,Challenge.prepare]; split <;> rfl
  rw [key,RosterProof.snoc,if_pos live]
  unfold z s at act; simp [RosterLog.observe,act,s,z]

theorem cutFind (x : Path u) (xs : List (Input u)) (i : Input u)
    (live : (process x.tape xs).count.x.out = 0) (Q : Nat) :
    find (book x.tape (xs++[i])) Q = Challenge.known (Challenge.before x xs i).1 Q := by
  rw [RosterProof.snoc,if_pos live]
  unfold find book
  simp only [RosterLog.observe,historyEq,Challenge.observe]
  rfl

-- The winning row is nonzero in every anchored first nonce column.
theorem anchored (x : Path u) (ar : Arithmetic x.tape)
    (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (clean : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j)
    (ch : ¬ ∃ j, matchesAt (2^256) (Challenge.log x) j)
    (short : Short x) (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (fresh : (Challenge.before x xs i).2 = true)
    (p : Challenge.Cut) (ep : p = (Challenge.before x xs i).1)
    (l : Challenge.Registered) (known : Challenge.known p p.key.2.1 = some l)
    (j : Nat) (lj : j < u.s) (anchor : Anchor p l (2*j+2)) :
    (p.nonce (2*j+2) + l.l.v (2*j+2)*(x.tape.challenge p.key%2^256))%x.tape.n ≠ 0 := by
  intro zero
  subst p
  obtain ⟨m,inv⟩ := cutOps x xs i
  have mem := List.mem_of_find?_eq_some known
  unfold Anchor at anchor
  split at anchor
  · rename_i inside
    rw [m] at anchor
    have slope := rosterActive x ar digest clean xs ys i part live l mem j lj inside anchor
    apply ch
    apply Challenge.detected x xs ys i part live fresh
    apply Challenge.Target.zero l j known lj
    unfold Challenge.zeroTest; dsimp only
    rw [if_pos inside]
    exact affineRoot ar _ m inv _ _ _ (short _) slope zero
  · rename_i off
    obtain ⟨pre,post,k,_,_,init,ro,pts⟩ := registration x xs ys i part live l mem
    have out : memberK (columns x.tape k.arg.ps) (2*j+2) = false := by
      simpa [Challenge.inK,pts,List.any_map,Function.comp_def,memberK] using off
    have elig := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp init).1).2
    have miss := (Bool.and_eq_true_iff.mp init).2
    rw [ro,rosterVector _ _ _ miss elig,outside _ _ _ out,Nat.zero_mul,Nat.add_zero] at zero
    rw [m] at anchor
    exact anchor zero

-- A delivered share in an anchored session uses a binding drawn before
-- the request that first asked the winning challenge. A draw at that
-- request has the winning key. A later draw equals a quotient of the
-- winning row, which the binding log lists.
theorem priorBeforeCut (x : Path u) (ok : accepted x) (ar : Arithmetic x.tape)
    (nr : NoReuse x) (short : Short x) (raw : ∀ key, x.tape.challenge key < 2^256)
    (digest : ¬ ∃ j, matchesAt (2^512) (digestLog x) j)
    (clean : ¬ ∃ j, matchesAt x.tape.n (RosterLog.log x) j)
    (bind : ¬ ∃ j, matchesAt x.tape.n (Binding.log x) j)
    (ch : ¬ ∃ j, matchesAt (2^256) (Challenge.log x) j)
    (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (active : (Challenge.before x xs i).2 = true)
    (p : Challenge.Cut) (ep : p = (Challenge.before x xs i).1)
    (l : Challenge.Registered) (known : Challenge.known p p.key.2.1 = some l)
    (agree : Agrees x p l) (won : Roster) (out : Output x p.key won)
    (j : Nat) (lj : j < u.s) (anchor : Anchor p l (2*j+2))
    (zero : terminalCoeff x ok ar.one (2*j+3) (by omega) (by unfold Budget.d; omega) = 0)
    (k : Nat) (hk : k < count x) (slotEq : slot x k = j)
    (w : Challenge.Prior) (r : Roster) (del : Delivery x j w r)
    (slope : mat x (k+1) (2*j+3) = w.b) : w ∈ p.prior := by
  have pos := Nat.lt_trans Nat.zero_lt_one ar.one
  have ne := deliveryKey x nr p.key won out j w r del
  have se := slopeOfZero x ok ar.one j lj k hk slotEq zero
  rw [slope] at se
  have ag (c) (pc : 0 < c) (lc : c ≤ u.d) : terminal x c%x.tape.n =
      (p.nonce c + x.tape.challenge p.key*l.l.v c)%x.tape.n := by
    rw [agree c pc lc,Nat.mod_eq_of_lt (raw _),Nat.mul_comm (l.l.v c)]
  have nz : (p.nonce (2*j+2) + x.tape.challenge p.key*l.l.v (2*j+2))%x.tape.n ≠ 0 := by
    rw [← ag _ (by omega) (by unfold Budget.d; omega),agree _ (by omega) (by unfold Budget.d; omega)]
    exact anchored x ar digest clean ch short xs ys i part live active p ep l known j lj anchor
  obtain ⟨pre,post,c,part',live',nested,rfl⟩ := deliveryOrigin x j w r del
  have hit : Binding.ratio x.tape
      (p.nonce (2*j+3) + x.tape.challenge p.key*l.l.v (2*j+3))
      (p.nonce (2*j+2) + x.tape.challenge p.key*l.l.v (2*j+2)) =
      some (drawn x.tape (process x.tape pre) c).b := by
    apply ratioHit ar _ _ _ (Nat.mod_lt _ pos) nz
    rw [← Nat.mul_mod_mod,← ag _ (by omega) (by unfold Budget.d; omega),Nat.mul_mod_mod,
      ← ag _ (by omega) (by unfold Budget.d; omega)]
    exact se
  subst p
  rw [cutPrior]
  have same (e : pre = xs) (f : c = i) : False := by
    subst e f
    exact ne (cutKey x pre c nested).symm
  have early (mid : List (Input u)) (e : xs = pre ++ c::mid) :
      drawn x.tape (process x.tape pre) c ∈ (Challenge.replayHistory x.tape xs {} {}).prior := by
    have m := priorKeep x.tape (pre++[c]) mid _ (drawnPrior x.tape pre c live' nested)
    rw [List.append_assoc,List.singleton_append] at m
    rwa [e]
  rcases List.append_eq_append_iff.mp (part.symm.trans part') with ⟨a',e1,e2⟩|⟨c',e1,e2⟩
  · cases a' with
    | nil =>
      rw [List.append_nil] at e1
      rw [List.nil_append] at e2
      injection e2 with f _
      exact False.elim (same e1 f.symm)
    | cons a mid =>
      rw [List.cons_append] at e2
      injection e2 with f rest
      subst f e1
      apply False.elim
      apply bind
      apply Binding.detected x _ post c part' live' nested
      have partA : selected x = (xs++[i]) ++ (mid++[c]) ++ post := by simp [part']
      have s0 := cutSeen x xs i live active
      have s1 := seenLater x nr (xs++[i]) (mid++[c]) post partA _ s0
      have f1 := persistsKey x nr ((xs++[i])++(mid++[c])) post partA _ s1
      have f0 := persistsKey x nr (xs++[i]) ((mid++[c])++post) (by simp [part']) _ s0
      have fb := f1.symm.trans (f0.trans ((cutFind x xs i live _).trans known))
      rw [show (xs++[i])++(mid++[c]) = (xs ++ i::mid) ++ [c] by simp,
        RosterProof.snoc,if_pos live'] at fb
      unfold find book at fb
      simp only [RosterLog.observe,historyEq,Challenge.observe] at fb
      rw [prepLists] at fb
      refine Binding.Target.old ⟨(Challenge.before x xs i).1.key,
        (Challenge.before x xs i).1.nonce,
        x.tape.challenge (Challenge.before x xs i).1.key⟩ l.l j ?_ lj ?_ hit
      · have m : (⟨(Challenge.before x xs i).1.key,(Challenge.before x xs i).1.nonce,
            x.tape.challenge (Challenge.before x xs i).1.key⟩ : Binding.Row) ∈
            (Binding.replayBook x.tape (xs ++ i::mid) {} {}).rows := by
          rw [Binding.cut]
          simp only [Binding.replayBook]
          refine rowsPersist _ _ _ _ _ ?_
          change _ ∈ (if (process x.tape xs).count.x.out = 0 then _ else _ : Binding.Book).rows
          rw [if_pos live]
          exact cutRow x.tape (process x.tape xs) i _ _ active
        unfold Binding.register
        split <;> exact m
      · rw [registerLists _ _ _ _ _ _ (listsAligned x.tape (xs ++ i::mid) {} {} {} rfl),
          List.find?_map]
        exact congrArg (Option.map Challenge.Registered.l) fb
  · cases c' with
    | nil =>
      rw [List.append_nil] at e1
      rw [List.nil_append] at e2
      injection e2 with f _
      exact False.elim (same e1.symm f)
    | cons a mid =>
      rw [List.cons_append] at e2
      injection e2 with f _
      subst f
      exact early mid e1

#print axioms priorBeforeCut
end Audit.Finite.Rows.Sessions
