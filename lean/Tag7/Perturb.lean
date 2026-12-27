module

public import Tag7.Journey

@[expose] public section
namespace Tag7
open Tag9 (Mask mask)

def plus (g f : Mask) : Mask := fun t => g t ^^ f t

theorem primary_plus (g f : Mask) (t i) :
    primary (plus g f) t i = (primary g t i ^^ (f t ^^ mask f t i)) := by
  unfold primary mask plus
  rw [Tag8.dif_xor]
  simp [Bool.xor_comm,Bool.xor_left_comm]

namespace Device

variable (B : Device)

theorem noHit (t j) : B.idle.hit t j = false := by simp [Motion.hit,idle]
theorem valid : B.idle.valid := fun t j _ h => by rw [B.noHit] at h; contradiction

theorem regular (t j) : B.idle.control t j=delay3 B.g t (width j) := primary_gap ..

def bend (r : Nat) (hr : r<B.N) (f : Mask) : B.Motion where
  p := plus B.g f
  q := fun t i => if i<gap r then primary (plus B.g f) t i else primary B.g t i ^^ f t
  front := fun t i => if i≤gap r then primary (plus B.g f) t i else primary B.g t i ^^ f t
  origin := by intro t;rw [ite_eq_left (gap_pos _),primary_first]
  endAt := by
    intro t
    rw [ite_eq_right (Nat.not_le.mpr (Motion.gap_inside hr)),B.last];rfl
  flow := by
    intro t i
    by_cases h : i<gap r
    · simp only [h,show i+1≤gap r by omega,↓reduceIte]
      exact primary_flow _ _ _
    simp only [h,show ¬i+1≤gap r by omega,↓reduceIte]
    have e := primary_flow B.g t i
    rw [count_odd] at e
    rw [count_odd,←e]
    simp [plus,Bool.xor_comm,Bool.xor_left_comm]
  stable := by
    intro t i h
    have := h _ hr
    simp only [show i ≤ gap r ↔ i<gap r by omega]

variable {B} {r : Nat} (hr : r<B.N) (f : Mask)

theorem bend_hit (t j) : (B.bend r hr f).hit t j = (decide (j=r) && mask f t (gap r)) := by
  simp only [Motion.hit,bend]
  rcases Nat.lt_trichotomy j r with h|h|h
  · simp [gap_lt h,Nat.le_of_lt (gap_lt h),Nat.ne_of_lt h]
  · subst j;simp [primary_plus,Bool.xor_comm,Bool.xor_left_comm]
  · simp [Nat.not_le.mpr (gap_lt h),Nat.not_lt.mpr (Nat.le_of_lt (gap_lt h)),Nat.ne_of_gt h]

theorem bend_control (t j) : (B.bend r hr f).control t j =
    (delay3 B.g t (width j) ^^ (if j ≤ r then
      f (t-width j) ^^ f (t-↑(2*width j:Nat)) ^^ f (t-↑(3*width j:Nat)) else f t)) := by
  simp only [Motion.control,bend]
  by_cases h : j≤r
  · rw [ite_eq_left (gap_le h),ite_eq_left h,primary_gap]
    simp [delay3,plus,Bool.xor_comm,Bool.xor_left_comm]
  rw [ite_eq_right (Nat.not_le.mpr (gap_lt (Nat.lt_of_not_le h))),ite_eq_right h,
      ←primary_gap];simp

theorem straight (t : Int) (x : Values)
    (zero : ∀ u, t-1-↑(gap r:Nat) ≤ u → u ≤ t-1 → f u=false) :
    (B.bend r hr f).view t x = B.idle.view t x := by
  have last := zero (t-1) (by omega) (by omega)
  have prev : (B.bend r hr f).p (t-1) = B.idle.p (t-1) := by simp [bend,plus,idle,last]
  have same (i) : (B.bend r hr f).q (t-1) i = B.idle.q (t-1) i := by
    simp only [bend,idle,primary_plus,last,Bool.xor_false,Bool.false_xor]
    split
    · next h =>
      rw [mask,Tag8.dif_clear (fun j hj hl => zero j (by omega) hl),Bool.xor_false]
    · rfl
  unfold Motion.view Motion.word
  rw [prev,show (B.bend r hr f).pad t=B.idle.pad t from
    funext fun i => by simp only [Motion.pad,prev,same]]

end Device
end Tag7
