module
public import Tag7.EndGrid

@[expose] public section
namespace Tag7
open Slot Grid

def during (r : Nat) (z : Int) := decide (z=0 ∨ z=U r)
def responses (z : Int) := decide (z=1 ∨ z=2 ∨ z=3)
def reaction (r j : Nat) (z : Int) :=
  if phase j=phase r then false else
  if r=0 then during r z else responses z || responses (z-U r)

def impulse (r j : Nat) (fire : Bool) (z : Int) : Pulse where
  p := fire && during r z
  q := fire && reaction r j z
  hit := decide (j=r) && (fire && decide (z=0 ∨ z=4*U r))

theorem impulse_none (r j z) : impulse r j false z = blank := by simp [impulse,blank]

theorem impulse_first (g : Gate) (j fire) : impulse g.row j fire 0=g.effect j false fire := by
  have := Grid.pos g.row
  by_cases h : j=g.row
  · subst j; simp [Gate.effect,testPulse,impulse,during,reaction]
  rw [Gate.effect,ite_eq_right h]
  by_cases hr : g.row=0
  · have := Nat.pos_of_ne_zero (by omega : j≠0)
    simp [hr,impulse,during,reaction,phase,this,Nat.ne_of_gt this,otherPulse]
  have hg : phase g.row=true := decide_eq_true (Nat.pos_of_ne_zero hr)
  have hc : responses 0=false := by decide
  have hd : responses (0-U g.row)=false := decide_eq_false (by omega)
  simp only [impulse,during,reaction,hg,ite_eq_right hr,hc,hd]
  simp [h,otherPulse]

theorem impulse_last (g : Gate) (j fire) :
    impulse g.row j fire (4*U g.row)=g.effect j true fire := by
  have := Grid.pos g.row
  have ha : during g.row (4*U g.row)=false := decide_eq_false (by omega)
  have hb : reaction g.row j (4*U g.row)=false := by
    rw [reaction];split
    · rfl
    split
    · exact ha
    next ne =>
      have := Grid.minimum (Nat.pos_of_ne_zero ne)
      rw [responses,responses,decide_eq_false (by omega),decide_eq_false (by omega)];rfl
  rw [impulse,hb,ha]
  by_cases h : j=g.row <;> simp [Gate.effect,h,testPulse,otherPulse]

/-- Cumulative local change from three early-row echoes. -/
def echoSum (fire bit : Bool) (z : Int) : Int :=
  if z≤1 then 0 else if z=2 then flipCost fire true else if z=3 then 0 else flipCost fire bit

def echoStep (fire bit : Bool) (z : Int) : Int :=
  if z=1 then flipCost fire true else if z=2 then flipCost fire false else
  if z=3 then flipCost fire bit else 0

theorem echo_diff (fire bit z) :
    echoSum fire bit (z+1) = echoSum fire bit z+echoStep fire bit z := by
  have eq : flipCost fire false= -flipCost fire true := by cases fire <;> rfl
  unfold echoSum echoStep;rw [eq]
  split <;> split <;> first | omega | (split <;> split <;> split <;> split <;> split <;> omega)

namespace Gate
open Grid
variable (g : Gate)

def localGain (j : Nat) (fire : Bool) (z : Int) :=
  if phase j = phase g.row then 0 else
  if g.row=0 then
    if z≤0 then 0 else if z≤U g.row then flipCost fire (message (g.write j) false)
    else flipCost fire (message (g.write j) false) + flipCost fire (message (g.write j) true)
  else echoSum fire (message (g.write j) false) z +
       echoSum fire (message (g.write j) true) (z-U g.row)

def credit (j : Nat) (fire : Bool) (z : Int) :=
  (if 0<z ∧ z≤U g.row then flipCost fire true else 0) + g.localGain j fire z

theorem lower (j fire z) : -4 ≤ g.credit j fire z := by
  have h (b : Bool) : -2 ≤ flipCost fire b := by cases fire <;> cases b <;> decide
  have e (b y) : -2 ≤ echoSum fire b y := by
    have := h b; have := h true
    unfold echoSum;split <;> first | omega | (split <;> first | omega | split <;> omega)
  have p : 0 ≤ flipCost fire true := by cases fire <;> decide
  have := e (message (g.write j) false) z
  have := e (message (g.write j) true) (z-U g.row)
  have := h (message (g.write j) false)
  have := h (message (g.write j) true)
  unfold credit localGain
  repeat' first | omega | split

theorem zero (j fire) (hz : z≤0) : g.credit j fire z=0 := by
  have := Grid.pos g.row
  simp (disch:=omega) [credit,localGain,echoSum,hz,ite_eq_left,ite_eq_right]

theorem high (j fire) (hz : 4*U g.row≤z) :
    g.credit j fire z=g.delta j fire := by
  have := Grid.pos g.row
  rw [credit,ite_eq_right (by omega),Int.zero_add,localGain,delta]
  split
  · rfl
  split
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),sumCost]
  next hr =>
    have := Grid.minimum (Nat.pos_of_ne_zero hr)
    simp (disch:=omega) only [echoSum,ite_eq_right,sumCost]

end Gate
end Tag7
