import RosterGuard
namespace Audit.Finite.Rows.RosterProof
open Audit.Concrete RosterLog
set_option maxHeartbeats 2000000
variable {u : Budget}

def RecordAt (t : Tape) (s : DriverState) (i : Input u) (l : Challenge.Registered) :=
  fresh t s i (answer t s i) ∧ l.l = (roster t s.db i.arg.ps).2.1 ∧
  l.points = (columns t i.arg.ps).map Column.vec

theorem points (t : Tape) (ps : List Point) :
    (columns t ps).map Column.vec =
    ps.map (fun p => if p.x == t.Y 1 then unit 1 else p.v) := by
  let f := fun p : Point => if p.x == t.Y 1 then unit 1 else p.v
  change _ = ps.map f
  have eq := congrArg (List.map f) (List.zipIdx_map_fst 0 ps)
  simp only [columns,List.map_map] at *
  exact eq

theorem source (t : Tape) (s : DriverState) (i : Input u) (h : Challenge.History)
    (l : Challenge.Registered) (mem : l ∈ (Challenge.prepare t s i (answer t s i) h).lists) :
    RecordAt t s i l ∨ l ∈ h.lists := by
  have e : (Challenge.prepare t s i (answer t s i) h).lists =
      (Challenge.register t s i (answer t s i).tag h).lists := by
    unfold Challenge.prepare; dsimp only; split <;> rfl
  rw [e] at mem
  unfold Challenge.register at mem; dsimp only at mem
  split at mem
  · rename_i f
    rcases List.mem_cons.mp mem with eq|old
    · subst l
      exact .inl ⟨by simp [fresh,f.1,f.2.1,f.2.2],rfl,(points _ _).symm⟩
    exact .inr old
  exact .inr mem

theorem past (x : Path u) (xs : List (Input u)) (l : Challenge.Registered)
    (mem : l ∈ (Challenge.replayHistory x.tape xs {} {}).lists) :
    ∃ (pre post : List (Input u)) (i : Input u), xs = pre ++ i::post ∧ (process x.tape pre).count.x.out = 0 ∧
      RecordAt x.tape (process x.tape pre) i l := by
  obtain ⟨zs,rfl⟩ : ∃ zs, xs = zs.reverse := ⟨xs.reverse,by simp⟩
  induction zs with
  | nil => simp [Challenge.replayHistory] at mem
  | cons i zs ih =>
    rw [List.reverse_cons,Challenge.cut] at mem
    rw [List.reverse_cons]
    have old (hit : l ∈ (Challenge.replayHistory x.tape zs.reverse {} {}).lists) :
        ∃ (pre post : List (Input u)) (j : Input u), zs.reverse ++ [i] = pre ++ j::post ∧
          (process x.tape pre).count.x.out = 0 ∧ RecordAt x.tape (process x.tape pre) j l := by
      obtain ⟨pre,post,j,part,rest⟩ := ih hit
      exact ⟨pre,post++[i],j,by rw [part,List.append_assoc]; rfl,rest⟩
    simp only [Challenge.replayHistory] at mem
    split at mem
    · rename_i live
      rcases source x.tape (process x.tape zs.reverse) i
          (Challenge.replayHistory x.tape zs.reverse {} {}) l mem with now|prev
      · exact ⟨zs.reverse,[],i,rfl,live,now⟩
      exact old prev
    exact old mem

theorem registration (x : Path u) (xs ys : List (Input u)) (i : Input u)
    (part : selected x = xs ++ i::ys) (live : (process x.tape xs).count.x.out = 0)
    (l : Challenge.Registered) (mem : l ∈ (Challenge.before x xs i).1.lists) :
    ∃ (pre post : List (Input u)) (j : Input u), selected x = pre ++ j::post ∧
      (process x.tape pre).count.x.out = 0 ∧ RecordAt x.tape (process x.tape pre) j l := by
  rcases source x.tape (process x.tape xs) i
      (Challenge.replayHistory x.tape xs {} {}) l mem with now|prev
  · exact ⟨xs,ys,i,part,live,now⟩
  obtain ⟨pre,post,j,h,rest⟩ := past x xs l prev
  exact ⟨pre,post++i::ys,j,by rw [part,h,List.append_assoc]; rfl,rest⟩

theorem historyEq (t : Tape) (xs : List (Input u)) (s : DriverState) (h : Book) :
    (replayBook t xs s h).hist = Challenge.replayHistory t xs s h.hist := by
  induction xs generalizing s h with
  | nil => rfl
  | cons i xs ih =>
    rw [replayBook,Challenge.replayHistory,ih]
    split <;> rfl

theorem outside (t : Tape) (cs : List Column) (k : Nat)
    (off : memberK cs k = false) :
    (cs.foldl (fun v a => mix t v a.vec a.raw) (fun _ => 0)) k = 0 := by
  obtain ⟨xs,rfl⟩ : ∃ xs, cs = xs.reverse := ⟨cs.reverse,by simp⟩
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    simp [List.reverse_cons,memberK] at off
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [mix]
    rw [ih (by simpa [memberK] using off.1)]
    simp [off.2]
end Audit.Finite.Rows.RosterProof
