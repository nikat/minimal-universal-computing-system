module
public import Tag7.Window

@[expose] public section
namespace Tag7.Slot
open Tape

def minimum (j : Nat) := baseH (decide (j=0)) (decide (j=2))

theorem phase_code (j : Nat) : phase j = !decide (j=0) := by
  cases j <;> rfl

theorem min_bounds (j : Nat) : 12 ≤ minimum j ∧ minimum j ≤ 16 := by
  unfold minimum baseH;split <;> omega

theorem terminal_main (j : Nat) (hj : 0<j) : term j 30 = true := by
  simp [term,endTap,Nat.ne_of_gt hj]

theorem terminal_extra (j : Nat) (hj : 2≤j) : term j 31 = odd j := by
  simp [term,endTap,show j≠0 by omega]

theorem terminal_near : (fun i => !term 0 i) = terminalA := by
  funext i;simp [term,endTap,terminalA]

namespace Panel
variable {R : Panel}

structure EndSlot (R : Panel) (j : Nat) : Prop where
  on : Active R
  pl : Plain R
  global_eq : R.g.centre = terminalG
  request : tap R = term j

theorem gate_idle {g : Gate} {j late} (h : GateSlot R g j late)
    (u : Bool) {x : Int} (hx : 20≤x) :
    Path (R.base (phase j) u) 1024 true x x := by
  have p := gate_path h u false (x:=x) (by omega) (fun _ => hx)
  have eg : g.effect j late false=blank := by
    unfold Gate.effect testPulse otherPulse blank;split <;> simp
  have zero : g.increment j late false=0 := by simp [Gate.increment,drift,flipCost]
  rw [eg,noEvent,zero,Int.add_zero,Bool.not_false,Bool.or_true] at p
  exact p

theorem terminal_path {j : Nat} (h : EndSlot R j) (u : Bool) {x : Int}
    (hx : minimum j+4 ≤ x) : Path (R.base (phase j) u) 1024 true x x := by
  have hx' := (min_bounds j).1
  rw [← R.noEvent _ _ (192+30)]
  apply neutral h.pl (by decide) (by omega)
  apply active_path h.on _ (by decide) (by omega) (by omega)
  rw [h.global_eq,h.request,phase_code]
  exact (terminal_go _ _ _).raise hx (by omega)

theorem display_path {j : Nat} (h : EndSlot R j) (u : Bool) {x y : Int}
    (hx : minimum j ≤ x) (hy : y=1+(x-minimum j)) :
    Path (R.base (phase j) u) 222 true x y := by
  have hx' := (min_bounds j).1
  have p := warm_path h.on x (by omega) (phase j) u (192+30) blank (by decide)
  rw [← R.noEvent _ _ (192+30)]
  apply p.join (m:=30)
  have pre : Path (focus (phase j) R.g.centre (tap R) 30 blank) 30 true x y := by
    rw [h.global_eq,h.request,phase_code]
    exact (terminal_low _ _ _).raise hx hy
  refine pre.copy ?_
  intro i hi
  rw [Tape.tail,tape,apply_blank,ctrl]
  have hw : atMid (phase j) (192+i) = atMid (phase j) i := mid_offset _ (by decide) _
  have hl : i<32 := by omega
  simp only [Window.inner _ _ hl,hw,focus,apply_blank,stretch,ite_eq_left hl,tap]

end Panel
end Tag7.Slot
