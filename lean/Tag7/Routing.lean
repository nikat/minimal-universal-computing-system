module

public import Tag7.Stage

@[expose] public section
namespace Tag7
open Slot Grid

theorem place_inj {s t : Int} {i j : Nat} (hi : i<1024) (hj : j<1024) :
    place s i=place t j ↔ s=t ∧ i=j := by unfold place;omega

theorem breaks_at (o z : Int) (r : Nat) (fire : Bool) {i : Nat} (hi : i<1024) :
    breaks o r fire (place (o+z) i) = (decide (i=strike r) && (fire && during r z)) := by
  have lt := strike_lt r
  have h : place (o+z) i = place o (strike r) ∨
      place (o+z) i = place o (strike r)+width r ↔
        i=strike r ∧ (z=0 ∨ z=U r) := by
    rw [show place o (strike r)+width r = place (o+U r) (strike r) by unfold place width U;omega,
        place_inj hi (by omega),place_inj hi (by omega)]
    omega
  rw [breaks,pulses,during]
  rw [Bool.eq_iff_iff];simp [h];grind

theorem earlier_echo (z : Int) {r : Nat} (hr : 0<r) :
    (during r (z-1) ^^ during r (z-2) ^^ during r (z-3)) =
    (responses z || responses (z-U r)) := by
  have := Grid.minimum hr
  have disj (a b c : Bool) (h1 : a=true → b=false ∧ c=false)
      (h2 : b=true → c=false) : (a ^^ b ^^ c)=(a || b || c) := by
    cases a <;> cases b <;> cases c <;> simp_all
  rw [disj]
  · rw [Bool.eq_iff_iff];simp [during,responses];omega
  · simp only [during,decide_eq_true_eq,decide_eq_false_iff_not];omega
  · simp only [during,decide_eq_true_eq,decide_eq_false_iff_not];omega

theorem row_echo (r j : Nat) (z : Int) (h : phase r ≠ phase j) :
    (if j≤r then during r (z-U j) ^^ during r (z-2*U j) ^^ during r (z-3*U j)
       else during r z) = reaction r j z := by
  rw [reaction,ite_eq_right (Ne.symm h)]
  by_cases e : r=0
  · have : ¬j≤r := by intro le;exact h (by rw [show j=r by omega])
    rw [ite_eq_right this,ite_eq_left e]
  have hr := Nat.pos_of_ne_zero e
  have hj : j=0 := by
    by_cases h0 : j=0
    · exact h0
    exact (h (by simp [phase,hr,Nat.pos_of_ne_zero h0])).elim
  rw [ite_eq_left (show j≤r by omega),ite_eq_right e,hj,show U 0=1 by rfl]
  simpa using earlier_echo z hr

namespace Device
variable {B : Device} {r : Nat} (hr : r<B.N) (o z : Int) (fire : Bool)

theorem event_at (j : Nat) {i : Nat} (hi : i<1024) :
    (B.bend r hr (breaks o r fire)).hit (place (o+z) i) j =
      (decide (i=strike r) && (impulse r j fire z).hit) := by
  have := strike_lt r
  rw [visit,impulse]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [place_inj hi (by omega),place_inj hi (by omega)]
  unfold U;cases fire <;> simp <;> grind

theorem signal_at (j : Nat) {i : Nat} (hi : i<1024) :
    let s := place (o+z) i
    let c := decide (i=strike r) && (impulse r j fire z).q
    (if mode s j then false else (B.bend r hr (breaks o r fire)).control s j) =
      (if mode s j then false else delay3 B.g s (width j) ^^ c) := by
  intro s c
  split
  · rfl
  next hm =>
    rw [bend_control]
    apply congrArg (Bool.xor _)
    rw [show s-width j=place (o+(z-U j)) i by unfold s place width U;omega,
        show s-↑(2*width j:Nat)=place (o+(z-2*U j)) i by unfold s place width U;omega,
        show s-↑(3*width j:Nat)=place (o+(z-3*U j)) i by unfold s place width U;omega]
    unfold c s
    simp only [breaks_at _ _ _ _ hi,impulse]
    by_cases h : i=strike r
    · have ne : phase r ≠ phase j := by
        unfold s mode at hm
        rw [par_place,h,strike_odd] at hm
        simpa using hm
      cases fire
      · simp
      simp only [h,decide_true,Bool.true_and]
      exact row_echo _ _ _ ne
    simp [h]
end Device
end Tag7
