module
public import Tag7.Perturb

@[expose] public section
namespace Tag7
open Tag9 (Mask delta differences differences_pow mask)

def point (h : Int) (fire : Bool) : Mask := fun t => fire && decide (t=h)
def pulses (h : Int) (r : Nat) (fire : Bool) : Mask := fun t =>
  fire && decide (t=h ∨ t=h+width r)

theorem pulses_delta (h r fire) :
    pulses h r fire = differences (width r) (point h fire) := by
  obtain ⟨k,hk⟩ := width_dyad r
  funext t
  rw [hk,differences_pow,←hk]
  have := (width_dyad r).pos
  by_cases ht : t=h
  · simp [pulses,point,ht,show h-↑(width r)≠h by omega]
  simp [pulses,point,ht,show t-↑(width r)=h ↔ t=h+width r by omega]

theorem double_hit (h r fire t) :
    mask (pulses h r fire) t (gap r) = (fire && decide (t=h ∨ t=h+4*width r)) := by
  rw [mask,pulses_delta,←Tag8.dif_add,gap_eq,show width r+3*width r=4*width r by omega]
  obtain ⟨k,hk⟩ := Dyad.mul (show Dyad 4 from ⟨2,rfl⟩) (width_dyad r)
  rw [hk,differences_pow,←hk]
  have := (width_dyad r).pos
  by_cases ht : t=h
  · simp [point,ht,show h-4*↑(width r)≠h by omega]
  simp [point,ht,show t-4*↑(width r)=h ↔ t=h+4*width r by omega]

def place (s : Int) (i : Nat) : Int := 1024*s+i
def strike (r : Nat) := 222+(phase r).toNat

theorem strike_lt (r) : strike r<224 := by unfold strike;cases phase r <;> decide
theorem place_shift (s : Int) (i j : Nat) :
    place s i-width j = place (s-stride j) i := by unfold place width;omega

theorem par_place (s : Int) (i : Nat) : par (place s i) = odd i := by
  unfold par place odd; rw [show (1024*s+↑i)%2=↑(i%2:Nat) by omega];simp;omega

theorem strike_odd r : odd (strike r) = phase r := by unfold strike;cases phase r <;> rfl

def breaks (o : Int) (r : Nat) (fire : Bool) := pulses (place o (strike r)) r fire

namespace Device
variable {B : Device} {r : Nat} (hr : r<B.N) (o : Int) (fire : Bool)

theorem visit (j : Nat) (t : Int) : (B.bend r hr (breaks o r fire)).hit t j =
    (decide (j=r) && (fire && decide (t=place o (strike r) ∨
       t=place (o+4*stride r) (strike r)))) := by
  rw [bend_hit,breaks,double_hit,show place o (strike r)+4*↑(width r)=
    place (o+4*stride r) (strike r) by unfold place width;omega]

theorem bends_valid (ha : B.g (place o (strike r)-1)=false)
    (hb : B.g (place (o+4*stride r) (strike r)-1)=false) :
    (B.bend r hr (breaks o r fire)).valid := by
  intro t j _ hit
  rw [visit] at hit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
  have := stride_pos r
  change (B.g (t-1) ^^ breaks o r fire (t-1))=false
  have eps : breaks o r fire (t-1)=false := by
    rw [breaks,pulses,decide_eq_false (by
      obtain ⟨_,_,h⟩ := hit; unfold place width at *;omega),Bool.and_false]
  rw [eps,Bool.xor_false]
  rcases hit.2.2 with ht|ht <;> rw [ht] <;> assumption

theorem restored (t : Int) (x : Values)
    (before : t ≤ place o (strike r) ∨ place (o+4*stride r) (strike r) < t) :
    (B.bend r hr (breaks o r fire)).view t x = B.idle.view t x := by
  apply straight
  intro u lo hi
  have := gap_eq r
  have := stride_pos r
  rw [breaks,pulses,decide_eq_false (by unfold width place at *;omega),Bool.and_false]

end Device
end Tag7
