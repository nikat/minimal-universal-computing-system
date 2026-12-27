module
public import Tag7.Active
public import Tag9.Base

@[expose] public section
namespace Tag7
open Tag9 (Change)

def shiftAmount : Change → Int
  | .up => 4
  | .stay => 0
  | .down => -4

def message (d : Change) (late : Bool) : Bool :=
  if late then decide (d=.up) else decide (d≠.down)

def flipCost (fire bit : Bool) : Int := if fire then -2*gain bit else 0

theorem sumCost (d : Change) (fire : Bool) :
    flipCost fire (message d false) + flipCost fire (message d true) =
    (if fire then shiftAmount d else 0) := by
  cases d <;> cases fire <;> rfl

/-- One elementary test. Only rows of the opposite phase can change. -/
structure Gate where
  row : Nat
  write : Nat → Change

def Gate.delta (g : Gate) (j : Nat) (fire : Bool) : Int :=
  if phase j = phase g.row then 0 else if fire then shiftAmount (g.write j) else 0

namespace Slot
open Tape

def dot (b : Bool) := 30+b.toNat
def global (src late : Bool) : Bits := fun i =>
  if late && decide (i=dot src) then false else decide (odd i=src)
def tested (src : Bool) : Bits := fun i => src || decide (i≠31)
def other (src b late bit : Bool) : Bits := fun i =>
  if (!src && b && !late && decide (i=dot src)) then bit else odd (i/2)
def testPulse (late fire : Bool) : Pulse := ⟨fire && !late,false,fire⟩
def otherPulse (src b late fire : Bool) : Pulse :=
  ⟨fire && !late,fire && !late && !src && b,false⟩

def drift (src b late fire bit : Bool) : Int :=
  flipCost (fire && !late) true + flipCost (fire && !late && !src && b) bit

theorem strike_dot (r) : strike r=192+dot (phase r) := by
  unfold strike dot;omega

theorem tested_yes (src late : Bool) :
    Path (focus src (global src late) (tested src) (dot src) (testPulse late true))
      64 false 16 (16+flipCost (!late) true) := by
  apply Tape.run;revert src late;decide +kernel

theorem tested_no (src late : Bool) :
    Path (focus src (global src late) (tested src) (dot src) (testPulse late false))
      64 true 20 20 := by
  apply Tape.run;revert src late;decide +kernel

theorem passive (src b late fire bit : Bool) :
    Path (focus b (global src late) (other src b late bit) (dot src) (otherPulse src b late fire))
      64 true 12 (12+drift src b late fire bit) := by
  apply Tape.run;revert src b late fire bit;decide +kernel

def endTap (helper flag parity : Bool) : Bits := fun i =>
  if helper then decide (i≠28)
  else if i=31 then parity else flag || decide (i≠0 ∧ i≠2)

def term (j : Nat) := endTap (decide (j=0)) (decide (j=2)) (odd j)

def baseH (helper flag : Bool) : Int := if helper || flag then 16 else 12

theorem terminal_go (helper flag o : Bool) :
    let x := baseH helper flag+4
    Path (focus (!helper) terminalG (endTap helper flag o) 30 blank) 64 true x x := by
  intro x
  apply Tape.run;unfold x;revert helper flag o;decide +kernel

theorem terminal_low (helper flag o : Bool) :
    Path (focus (!helper) terminalG (endTap helper flag o) 30 blank) 30 true
      (baseH helper flag) 1 := by
  apply Tape.run;revert helper flag o;decide +kernel

end Slot

namespace Gate
open Slot Tape
variable (g : Gate)

def centre (late : Bool) := global (phase g.row) late

def request (j : Nat) (late : Bool) :=
  if j=g.row then tested (phase g.row)
  else other (phase g.row) (phase j) late (message (g.write j) false)

def echo (j : Nat) (late : Bool) : Bits := fun _ => message (g.write j) late

def effect (j : Nat) (late fire : Bool) :=
  if j=g.row then testPulse late fire else otherPulse (phase g.row) (phase j) late fire

def increment (j : Nat) (late fire : Bool) :=
  drift (phase g.row) (phase j) late fire (message (g.write j) false)

theorem nonneg (j late fire) : 0 ≤ g.increment j late fire := by
  unfold increment drift
  generalize phase g.row=s, phase j=b, message _ _=m
  cases s <;> cases b <;> cases m <;> cases late <;> cases fire <;> decide

theorem event (j : Nat) (late fire : Bool) (x : Int) (hx : 12≤x)
    (h : j=g.row → if fire then x=16 else 20≤x) :
    Path (focus (phase j) (g.centre late) (g.request j late) (dot (phase g.row))
      (g.effect j late fire)) 64 (decide (j≠g.row) || !fire) x (x+g.increment j late fire) := by
  by_cases hj : j=g.row
  · subst j
    specialize h rfl
    have eq : g.increment g.row late fire=flipCost (fire && !late) true := by
      unfold increment drift
      cases phase g.row <;> simp [flipCost]
    rw [eq,request,effect,ite_eq_left rfl,ite_eq_left rfl,decide_eq_false (by simp),Bool.false_or]
    cases fire with
    | true => rw [show x=16 from h];exact tested_yes _ _
    | false =>
      rw [show flipCost (false && !late) true = 0 by rfl,Int.add_zero]
      exact (tested_no ..).raise h (by omega)
  rw [request,effect,ite_eq_right hj,ite_eq_right hj,decide_eq_true hj,Bool.true_or]
  exact (passive (phase g.row) (phase j) late fire (message (g.write j) false)).raise
    hx (by unfold increment;omega)

end Gate
end Tag7
