module
public import Tag7.Route

@[expose] public section
namespace Tag7.Book.Appears
open Tag9 (Mask)
open Slot Grid Tape

variable {P : Book} {g : Mask} {u : Bool} {c : Int} {f : Int → Bool}
    (A : P.Appears g u c f) {j k : Nat} (hj : j<P.N)
    {x y : Int}
include A hj

theorem pause (hi : k<P.endIndex) (hx : 12≤x) (pass : 20≤x ∨ 4+P.code.length≤k)
    (lo : 4≤k) : Route g j (P.time c k) (P.time c (k+1)) x x := by
  have hk : k<P.stages := Nat.lt_trans hi P.final_lt
  refine ⟨_,P.tick c k,?_⟩
  by_cases last : 4+P.code.length≤k
  · have task := P.task_rest last hi
    apply slots_path (fun _ => x)
    intro i hi
    rw [time,tail_line,←slot_add]
    apply (A.atStage hk hi hj).follow (by decide)
    apply Panel.idle_path _ _ _ (P.plain f hk hi hj (by rw [task];rfl)) x hx
    simp only [panel,collect,P.win_here f hk (i:=i) (by omega) (by omega),task,buildWindow]
  have le : k-4<P.code.length := by omega
  have task : P.task k=.gate P.code[k-4] := by
    have z := P.task_gate (List.getElem?_eq_getElem le)
    rwa [show 4+(k-4)=k by omega] at z
  exact (A.group hk task).silentA hj x (by omega)

theorem waiting (lo : 4≤k) (hi : k≤P.endIndex) (hx : 12≤x)
    (pass : 20≤x ∨ 4+P.code.length≤k) :
    Route g j (P.time c k) (P.time c P.endIndex) x x := by
  suffices ∀ n, k+n≤P.endIndex → Route g j (P.time c k) (P.time c (k+n)) x x by
    simpa [Nat.add_sub_of_le hi] using this (P.endIndex-k) (by omega)
  intro n
  induction n with
  | zero => intro _;exact Route.stay ..
  | succ n ih =>
    intro h
    exact (ih (by omega)).trans (A.pause hj (by omega) hx (by omega) (by omega))

theorem before_end (hx : 12≤x) :
    Route g j (P.time c P.endIndex) (slotTime (c+P.finish)) x x := by
  have := span_pos P.N
  refine ⟨1024*(span P.N-1),?_,?_⟩
  · rw [time,←slot_add,←P.final_slot,show c+P.start P.endIndex+↑(span P.N-1:Nat)=
        c+(P.start P.endIndex+↑(span P.N)-1) by omega]
  apply slots_path (fun _ => x)
  intro i hi
  have hl : i<span P.N := by omega
  rw [time,tail_line,←slot_add]
  apply (A.atStage P.final_lt hl hj).follow (by decide)
  apply Panel.idle_path _ _ _ (P.plain f P.final_lt hl hj (by rw [P.final_task];rfl)) x hx
  simp only [panel,collect,P.win_here f P.final_lt (i:=i) (by omega) (by omega),P.final_task,buildWindow]
  exact decide_eq_false (by omega)

theorem leave (hx : Slot.minimum j+4 ≤ x) :
    Route g j (P.time c P.endIndex) (slotTime c+P.B) x x := by
  have := (min_bounds j).1
  exact (A.before_end hj (by omega)).trans ⟨1024,P.final_time c,
    (A.endSlot hj).follow (by decide) (Panel.terminal_path (P.end_panel f hj) u hx)⟩

theorem rise (hx : Slot.minimum j ≤ x) (hy : y=1+(x-Slot.minimum j)) :
    Route g j (P.time c P.endIndex) (slotTime (c+P.finish)+222) x y := by
  have := (min_bounds j).1
  exact (A.before_end hj (by omega)).trans ⟨222,rfl,
    (A.endSlot hj).follow (by decide) (Panel.display_path (P.end_panel f hj) u hx hy)⟩

theorem high (hx : 20≤x) : Route g j (P.time c 4) (slotTime c+P.B) x x := by
  have := P.last_room;have := (min_bounds j).2
  exact (A.waiting hj (by decide) (by omega) (by omega) (.inl hx)).trans (A.leave hj (by omega))

end Tag7.Book.Appears
