module
public import Tag7.Program

@[expose] public section
namespace Tag7
open Slot

def exiting (H : Nat) : Values :=
  fun j => if j=1 then 16+4*H else Slot.minimum j

theorem exit_ok (H j : Nat) : Slot.minimum j≤exiting H j ∧
    (↑(display H j):Int)=1+(exiting H j-Slot.minimum j) := by
  by_cases h : j=1
  · subst j
    have e : Slot.minimum 1=12 := rfl
    simp only [display,exiting,↓reduceIte,e]
    omega
  simp [display,exiting,h]

namespace Book
variable (P : Book) (T : P.block.Tuning)

theorem complete {x : Values} {H : Nat} (ops : Runs P.N P.code x (exiting H))
    (limit : T.c.k≤H) :
    Reports (P.opening T x) (answer H) := by
  have r := P.arrive T ops (fun j _ => Int.le_trans (min_bounds j).1 (exit_ok H j).1)
  have e : slotTime (0+P.finish)+222 = (P.setup T).t-1 := by
    change _=P.block.now-1-1
    rw [P.now];unfold epoch slotTime place;omega
  have lt : P.time 0 P.endIndex < slotTime (0+P.finish)+222 := by
    have := P.large;have := P.sp;rw [←P.final_slot]
    unfold time slotTime place;omega
  have a := Route.cruise (B:=(P.setup T).device) (a:=exiting H)
    (b:=fun j => ↑(display H j)) (fun j hj =>
      (P.low T).rise hj (exit_ok H j).1 (exit_ok H j).2) lt
  have display_eq : level (fun j => ↑(display H j)) = display H := by funext j; simp [level]
  have q := r.trans a
  rw [e,Device.Motion.view,display_eq] at q
  exact ((P.setup T).report H (P.ready T) limit).pre q.walk

end Book
end Tag7
