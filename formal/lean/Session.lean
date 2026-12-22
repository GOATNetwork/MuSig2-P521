import Domain
namespace Audit.Finite.Instance
open Audit.Concrete Audit.Exact Adaptive Domain
open scoped Classical
noncomputable section
variable (g : Group) (u : Budget) {A : Type} (fuel time : A → Nat)
  (output : ∀ a, 1 ≤ time a)

def opening : Input u := ⟨.start,{size := Nat.zero_le _},0⟩
theorem single (y : Nat) : [(⟨y,unit 1⟩ : Point)].length ≤ u.N := Nat.le_trans (Nat.le_succ 1) u.nOK
def closing (y k P R : Nat) : Input u :=
  ⟨.finish,{ ps := [⟨y,unit 1⟩], size := single u y, U := ⟨P,unit 2⟩, V := ⟨R,unit 3⟩, k := k },0⟩

-- Open one session, then close it on the honest key alone with the
-- nonce points the challenger returned.
def session (B : Nat) : A → Policy u := fun _ y h =>
  match h with
  | [] => some (opening u)
  | [.pair k U V] => if y < B ∧ U < B ∧ V < B then some (closing u y k U V) else none
  | _ => none

theorem playStop (t : Tape) (share : Nat → Nat → Nat → Nat) (ask : Policy u) (n : Nat)
    (st : DriverState) (stop : ask (t.Y 1) st.answers = none) : (play t share ask n st).1 = [] := by
  cases n with
  | zero => rfl
  | succ n => simp only [play]; split <;> simp [stop]

theorem respondAnswers (t : Tape) (share : Nat → Nat → Nat → Nat) (st : DriverState) (i : Input u)
    (live : st.count.x.out = 0) : (respond t share st i).answers =
      (dispatchWith share t st.db st.live st.count.x.starts st.count.x.delivered i.port i.arg).answer ::
        st.answers := by
  simp [respond,update,live]

theorem sessionInput (B : Nat) (a : A) (w : World) :
    let t := tape g w
    let x := (run g u (session u B) fuel time a w).input
    x = [] ∨ x = [opening u] ∨ x = [opening u,closing u (t.Y 1) 1 (t.Y 2) (t.Y 3)] := by
  simp only [run,Selection.execute]
  generalize tape g w = t
  have a1 : (respond t (oracleShare t) {} (opening u)).answers = [.pair 1 (t.Y 2) (t.Y 3)] := by
    rw [respondAnswers _ _ _ _ _ rfl]; rfl
  cases fuel a with
  | zero => left; rfl
  | succ n =>
    right
    have first : (play t (oracleShare t) (session u B a) (n+1) {}).1 =
        opening u :: (play t (oracleShare t) (session u B a) n
          (respond t (oracleShare t) {} (opening u))).1 := by
      simp [play,session,zero]
    rw [first]
    cases n with
    | zero => left; rfl
    | succ n =>
      simp only [play]
      split
      · rename_i live
        rw [a1]
        simp only [session]
        by_cases c : t.Y 1 < B ∧ t.Y 2 < B ∧ t.Y 3 < B
        · right
          simp only [c,and_self,if_true,List.cons.injEq,true_and]
          refine playStop u _ _ _ _ _ ?_
          rw [respondAnswers _ _ _ _ _ live,a1]
          generalize (dispatchWith _ _ _ _ _ _ _ _).answer = z
          cases z <;> rfl
        · left
          simp only [c,if_false]
      · left; rfl

theorem dotUnitAt (t : Tape) (j d : Nat) (pos : 1 ≤ j) (le : j ≤ d) :
    Rows.dot t (unit j) d = t.log (t.Y j) % t.n := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : j = d+1
    · subst e
      have z : ∀ k, k ≤ d → Rows.dot t (unit (d+1)) k = 0 := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih => simp [Rows.dot,ih (by omega),unit,show k+1 ≠ d+1 by omega]
      simp [Rows.dot,z d (Nat.le_refl _),unit]
    · simp [Rows.dot,ih (by omega),unit,show d+1 ≠ j by omega]

theorem sessionAt (hs : 1 ≤ u.s) (faithful : ∀ P, g.log P = 0 → P = 0)
    (w : World) (y1 : (tape g w).Y 1 ≠ 0) (st : DriverState) (i : Input u)
    (hi : i = opening u ∨ i = closing u ((tape g w).Y 1) 1 ((tape g w).Y 2) ((tape g w).Y 3)) :
    Rows.Sessions.AdmissibleAt (tape g w) st i := by
  have n0 : 0 < g.n := Nat.lt_trans Nat.zero_lt_one g.one
  have d3 : 3 ≤ u.d := by unfold Budget.d; omega
  have rep : ∀ j, 1 ≤ j → j ≤ u.d → Rows.Represents (tape g w) u.d ((tape g w).Y j) (unit j) := by
    intro j p l
    show ((unit j) 0 + Rows.dot _ (unit j) u.d) % g.n = g.log ((tape g w).Y j)
    rw [dotUnitAt _ j _ p l]
    simp only [unit,show ¬ 0 = j by omega,if_false,Nat.zero_add]
    show g.log ((tape g w).Y j) % g.n % g.n = g.log ((tape g w).Y j)
    rw [Nat.mod_mod]
    exact Nat.mod_eq_of_lt (g.small _)
  have co : ∀ j, Rows.Coeff (tape g w) u.d (unit j) := by
    intro j c _ _
    show unit j c < g.n
    unfold unit; split
    · exact g.one
    · exact n0
  rcases hi with rfl | rfl
  · refine ⟨⟨fun h => ?_,fun h => ?_,fun h => ?_⟩,co 0,fun p hp => ?_,fun f => ?_⟩
    · simp [opening] at h
    · simp [opening] at h
    · simp [opening] at h
    · simp [opening] at hp
    · simp [RosterLog.fresh,opening,answer,dispatch,dispatchWith,addsList,transition] at f
  · refine ⟨⟨fun _ => rep 2 (by omega) (by omega),fun _ => rep 3 (by omega) (by omega),
      fun _ p hp => ?_⟩,co 2,fun p hp => ?_,fun _ => ⟨?_,_,_,rfl,?_⟩⟩
    · simp only [closing,List.mem_singleton] at hp
      subst hp
      exact rep 1 (by omega) (by omega)
    · simp only [closing,List.mem_singleton] at hp
      subst hp
      exact co 1
    · simp [closing,names]
    · show g.log ((tape g w).Y 1) % g.n ≠ 0
      rw [Nat.mod_eq_of_lt (g.small _)]
      exact fun h => y1 (faithful _ h)

theorem openCount (t : Tape) :
    let c := (stepRequest t {} (opening u)).count.x
    c.out = 0 ∧ c.words = 4 ∧ c.starts = 1 ∧ c.hl = 0 ∧ c.hw = 0 ∧ c.hb = 0 ∧ c.hc = 0 := by
  simp [stepRequest,update,answer,dispatch,dispatchWith,advance,event,opening,transition,framed,
    overheadWords,zero]

theorem closeCount (t : Tape) (st : DriverState) (y k P R : Nat) :
    let c := (stepRequest t st (closing u y k P R)).count.x
    c.words ≤ st.count.x.words + (3*u.p+8) ∧ c.starts = st.count.x.starts ∧
    c.hl = st.count.x.hl ∧ c.hw = st.count.x.hw ∧ c.hb = st.count.x.hb ∧ c.hc = st.count.x.hc := by
  unfold stepRequest
  split
  · simp only [update,answer,dispatch,dispatchWith,advance,event,closing,framed,overheadWords]
    repeat' split
    all_goals simp [transition]
    all_goals omega
  · simp

theorem sessionSelected (B : Nat) (a : A) (w : World) :
    let t := tape g w
    let x := selected (run g u (session u B) fuel time a w)
    x = [] ∨ t.Y 1 ≠ 0 ∧
      (x = [opening u] ∨ x = [opening u,closing u (t.Y 1) 1 (t.Y 2) (t.Y 3)]) := by
  simp only [selected]
  split
  · exact .inl rfl
  · rename_i id
    rcases sessionInput g u fuel time B a w with e | e
    · exact .inl e
    · refine .inr ⟨fun z => id ?_,e⟩
      simp only [identity,List.any_eq_true,List.mem_range,beq_iff_eq]
      exact ⟨0,by unfold Budget.d; omega,z⟩

theorem sessionWithin (B : Nat) (hs : 1 ≤ u.s) (hL : 3*u.p+12 ≤ u.L) (keys : List Address)
    (a : A) (w : World) :
    accepted ((source g u (session u B) fuel time output keys).trial a w).path := by
  have e := sessionSelected g u fuel time B a w
  have o := openCount u (tape g w)
  show u.Fits (process (tape g w) (selected (run g u (session u B) fuel time a w))).count.x
  rcases e with e | ⟨_,e | e⟩ <;> rw [e]
  · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  · simp only [process,List.foldl_cons,List.foldl_nil]
    simp only at o
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega
  · simp only [process,List.foldl_cons,List.foldl_nil]
    have c := closeCount u (tape g w) (stepRequest (tape g w) {} (opening u))
      ((tape g w).Y 1) 1 ((tape g w).Y 2) ((tape g w).Y 3)
    simp only at o c
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem sessionAdmissible (B : Nat) (hs : 1 ≤ u.s) (faithful : ∀ P, g.log P = 0 → P = 0)
    (a : A) (w : World) :
    Rows.Sessions.Admissible (run g u (session u B) fuel time a w) := by
  intro xs ys i part _
  have mem : i ∈ selected (run g u (session u B) fuel time a w) := by rw [part]; simp
  rcases sessionSelected g u fuel time B a w with e | ⟨y1,e⟩
  · rw [e] at mem; cases mem
  · apply sessionAt g u hs faithful w y1
    rcases e with e | e <;> rw [e] at mem <;> simp at mem
    · exact .inl mem
    · exact mem

theorem sessionBounded (B M : Nat) (pos : 0 < B) (a : A) : Bounded u (session u B) B M a := by
  intro y h i e
  simp only [session] at e
  split at e
  · cases e
    exact ⟨fun p hp => (by cases hp),pos,pos,pos,⟨Nat.zero_le _,fun x hx => (by cases hx)⟩⟩
  · split at e
    · rename_i c
      cases e
      refine ⟨fun p hp => ?_,c.2.1,c.2.2,pos,⟨Nat.zero_le _,fun x hx => (by cases hx)⟩⟩
      simp only [closing,List.mem_singleton] at hp
      subst hp
      exact c.1
    · cases e
  · cases e

theorem sessionDistinct (B : Nat) (a : A) : Distinct u (session u B) a := by
  intro y h i e
  simp only [session] at e
  split at e
  · cases e; exact List.nodup_nil
  · split at e
    · cases e; simp [closing,names]
    · cases e
  · cases e

-- A worked instance with a signing session: open a session, then close
-- it on the honest key alone with the returned nonce points. The group
-- needs one more law here: only the identity encoding has logarithm zero.
theorem sessionSecurity (B M : Nat) (big : 2^512 ≤ B) (add : ∀ P Q, g.add P Q < B)
    (faithful : ∀ P, g.log P = 0 → P = 0) (hs : 1 ≤ u.s) (hL : 3*u.p+12 ≤ u.L) (a : A) :
    let G := (source g u (session u B) fuel time output (smallKeys B M u.N)).game
      (law g u (session u B) fuel time output (smallKeys B M u.N)
        (sessionWithin g u fuel time output B hs hL _))
    G.family.shift (G.family.probability (G.family.realWin a)) ≤
      G.family.probability (fun w => recovered (G.run a w)) :=
  boundedSecurity g u (session u B) fuel time output B M big add
    (sessionWithin g u fuel time output B hs hL _) a
    (sessionBounded u B M (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) big) a)
    (sessionDistinct u B a) (fun w _ => sessionAdmissible g u fuel time B hs faithful a w)

#print axioms sessionSecurity
end
end Audit.Finite.Instance
