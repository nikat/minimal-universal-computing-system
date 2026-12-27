module
public import Tag7.Finite

@[expose] public section
namespace Tag7.Slot

/-- Bits inside the 576-command neutral part at the end of a slot.
All three delayed taps share the same underlying neutral pattern. -/
def shade (u flip defect : Bool) (c : Nat) :=
  tail defect c ^^ (flip && toggle u (c%512))

def buffer (b u f g d e : Bool) : Tape :=
  regular b (fun i => shade u f d (448+i)) (fun i => !shade u g e (448+i))

def changeP (f d : Bool) : Int := if d then 4*gain f else 0
def changeQ (g e : Bool) : Int := if e then -2*gain g else 0

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem buffer_idle (b u f g : Bool) :
    Tape.Path (buffer b u f g false false) 576 true 12 12 := by
  apply Tape.run;revert b u f g;decide +kernel

theorem buffer_drop (b u f : Bool) :
    Tape.Path (buffer b u f f true false) 576 true 12 (12+4*gain f) := by
  apply Tape.run;revert b u f;decide +kernel

theorem buffer_echo (b u f : Bool) :
    Tape.Path (buffer b u f f false true) 576 true 12 (12-2*gain f) := by
  apply Tape.run;revert b u f;decide +kernel

theorem buffer_path (b u f g d e : Bool) (both : d=true ∨ e=true → f=g)
    (one : d=true → e=false) (x : Int) (hx : 12≤x) :
    Tape.Path (buffer b u f g d e) 576 true x (x+changeP f d+changeQ g e) := by
  cases d <;> cases e
  · exact (buffer_idle ..).raise hx (by simp [changeP,changeQ];omega)
  · rw [both (.inr rfl)]
    exact (buffer_echo ..).raise hx (by simp [changeP,changeQ];omega)
  · rw [both (.inl rfl)]
    exact (buffer_drop ..).raise hx (by simp [changeP,changeQ];omega)
  · have := one rfl;contradiction

theorem shade_sum (u a b c d e f : Bool) (i : Nat) :
    (shade u a d i ^^ shade u b e i ^^ shade u c f i) =
      shade u (a ^^ b ^^ c) (d ^^ e ^^ f) i := by
  unfold shade tail
  by_cases h : i%512=460 ∨ i%512=461
  · have hi (x : Bool) : (x=true ∧ i%512=460 ∨ x=true ∧ i%512=461) ↔ x=true := by grind
    simp only [hi]
    generalize neutral i=v,toggle u (i%512)=w
    cases v <;> cases w <;> cases a <;> cases b <;> cases c <;>
      cases d <;> cases e <;> cases f <;> rfl
  simp [show i%512≠460 by omega,show i%512≠461 by omega]
  generalize neutral i=v,toggle u (i%512)=w
  cases v <;> cases w <;> cases a <;> cases b <;> cases c <;> rfl

end Tag7.Slot
