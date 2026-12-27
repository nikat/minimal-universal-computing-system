module
public import Tag7.Price

@[expose] public section
namespace Tag7
open Slot Grid Tape

structure GateFrame (N : Nat) (R : Panel) (g : Gate) (j : Nat) (z : Int) : Prop where
  pl : R.Plain
  active : z=0 ∨ z=4*U g.row → Active R
  other : z≠0 → z≠4*U g.row → R.g.active=false
  controls : 0≤z → z≤4*U g.row →
    R.g.centre=build N g z ∧ tap R=sum3 (build N g) z j

theorem impulse_out {z : Int} (fire : Bool) (j : Nat) (off : z<0 ∨ 4*U r<z) :
    impulse r j fire z = blank := by
  have := Grid.pos r
  have m : reaction r j z=false := by
    rw [reaction]; split
    · rfl
    split
    · exact decide_eq_false (by omega)
    rw [responses,responses,decide_eq_false (by omega),decide_eq_false (by omega)];rfl
  rw [impulse,m,during,decide_eq_false (by omega),decide_eq_false (show ¬(z=0 ∨ z=4*U r) by omega)];simp [blank]

namespace GateFrame
variable {N j : Nat} {z : Int} {R : Panel} {g : Gate} (w : GateFrame N R g j z)

def strong (g : Gate) (j : Nat) (fire : Bool) := decide (j≠g.row) || !fire

include w in
theorem run (u fire : Bool) (hj : j<N) {x : Int} (hx : 16≤x)
    (hv : j=g.row → if fire then x=16 else 20≤x) :
    Path (R.tape (phase j) u (strike g.row) (impulse g.row j fire z)) 1024
       (strong g j fire) (x+g.credit j fire z) (x+g.credit j fire (z+1)) := by
  have lb : 12≤x+g.credit j fire z := by have := g.lower j fire z;omega
  have hb : 12≤x+g.credit j fire (z+1) := by have := g.lower j fire (z+1);omega
  have := Grid.pos g.row
  by_cases first : z=0
  · subst z
    obtain ⟨eg,eq⟩ := w.controls (by omega) (by omega)
    rw [at_first] at eg
    rw [first_request N g hj] at eq
    have h : R.GateSlot g j false := ⟨w.active (.inl rfl),w.pl,eg,eq⟩
    rw [impulse_first,g.zero _ _ (by omega),Int.add_zero,Int.zero_add,g.handoff]
    exact Panel.gate_path h _ _ (by omega) hv
  by_cases last : z=4*U g.row
  · subst z
    obtain ⟨eg,eq⟩ := w.controls (by omega) (by omega)
    rw [at_last] at eg
    rw [last_request N g hj] at eq
    have h : R.GateSlot g j true := ⟨w.active (.inr rfl),w.pl,eg,eq⟩
    have end_ok : j=g.row →
        if fire then x+g.credit j fire (4*U g.row)=16 else 20≤x+g.credit j fire (4*U g.row) := by
      intro e
      rw [g.high j fire (by omega),Gate.delta,ite_eq_left (show phase j=phase g.row by rw [e]),Int.add_zero]
      exact hv e
    have hit := Panel.gate_path h u fire lb end_ok
    have zero : g.increment j true fire=0 := by simp [Gate.increment,drift,flipCost]
    rw [zero,Int.add_zero,g.high j fire (z:=4*U g.row) (by omega)] at hit
    rw [impulse_last,g.high _ _ (by omega),g.high _ _ (by omega)]
    exact hit
  by_cases inside : 0≤z ∧ z≤4*U g.row
  · obtain ⟨eg,eq⟩ := w.controls inside.1 inside.2
    rw [strike_dot]
    refine (Panel.modified_path _ _ _ _ (w.other first last) w.pl ?_ lb hb ?_).weak _
    · simp [impulse,first,last]
    rw [eg,eq,g.account hj first,Int.add_assoc]
  rw [impulse_out fire j (by omega),Panel.noEvent]
  have same : g.credit j fire (z+1) = g.credit j fire z := by
    by_cases h : z<0
    · rw [g.zero _ _ (by omega),g.zero _ _ (by omega)]
    rw [g.high _ _ (by omega),g.high _ _ (by omega)]
  rw [same]
  exact (Panel.idle_path _ _ (w.other first last) w.pl _ lb).weak _

end GateFrame
end Tag7
