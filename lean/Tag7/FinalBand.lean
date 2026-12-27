module
public import Tag7.Live

@[expose] public section
namespace Tag7
open Seven Seven.Letter

def landing (a f : Bits) (i : Nat) := rightBit a f (i+1)
def shell (a f : Bits) (i j : Nat) := slice (rightBit a f) (i+1) (j-i)

theorem shell_cat {i j k : Nat} (ij : i ≤ j) (jk : j ≤ k) (a f : Bits) :
    shell a f i j ++ shell a f j k = shell a f i k := by
  unfold shell
  rw [show k-i=(j-i)+(k-j) by omega,slice_cat,show i+1+(j-i)=j+1 by omega]

theorem landing_pair (a f : Bits) (i : Nat) :
    (landing a f i ^^ landing a f (i+1)) =
      (pas (fun j => a (j+1)) (i+1) ^^ f ((i+1)/4)) := by
  unfold landing rightBit
  rw [show pas a (i+1+1) = (pas a (i+1) ^^ pas (fun j => a (j+1)) (i+1)) by rw [pas]]
  rw [odd_next (i+1)]
  by_cases h : odd (i+1) = true
  · simp [h,Bool.xor_comm,Bool.xor_left_comm]
  have he : (i+1+1)/4=(i+1)/4 := by unfold odd at h;simp at h;omega
  rw [he,Bool.eq_false_iff.mpr h]
  simp [Bool.xor_comm,Bool.xor_left_comm]

namespace Device
variable (D' : Device)

/-- In the part of the last sweep after the helper, each old cell
leaves exactly one clock cell. The two local parities are inverted
relative to the cells in front of the helper. -/
theorem final_band (t : Int) (hz : D'.g t = false) (f : Bits) (x : Bool)
    {i j : Nat} (pos : 0 < i) (lt : i<j)
    (state : ∀ k, i≤k → k<j → f ((k+1)/4) = x) :
    let a := age D'.g (t+1)
    let q := primary D'.g t
    ∃ w, Triple (q i ^^ x) (!odd i) (!odd i) (band (D'.idle.pad t) i j)
        (q j ^^ x) (!odd j) (!odd j) w ∧
        Spine (landing a f i) w (shell a f i j) (landing a f j) := by
  intro a q
  let line : Bits := fun k => q k ^^ x
  let new : Padding := fun k => count (line k) (true ^^ odd k)
  have step (k) : (line k ^^ odd (D'.idle.pad t k)) = line (k+1) := by
    unfold line
    rw [Bool.xor_right_comm]
    exact congrArg (· ^^ x) (primary_flow D'.g t k)
  have tr := live_band line line true (D'.idle.pad t) new lt (fun k _ _ => step k)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  simp only [Bool.true_xor] at tr
  refine ⟨_,tr,?_⟩
  have ident (k) : q k = (pas (fun i => a (i+1)) (k+1) ^^ sign k) := by
    have he : (fun i => a (i+1)) = age D'.g t := by
      funext i; unfold a age;congr 1;omega
    rw [he,age_pas]
    unfold q primary
    rw [hz,Bool.false_xor];rfl
  have sp : Spine (landing a f i) (band new i j) (slice (landing a f) i (j-i))
      (landing a f j) := by
    apply spine_band _ _ (Nat.le_of_lt lt)
    intro k hk hk'
    have ph : sign k = !odd k := by
      unfold sign odd
      by_cases hl : k%2=1
      · simp [hl]
      · simp [show k%2=0 by omega, show 0<k by omega]
    have hl := landing_pair a f k
    rw [state _ hk hk'] at hl
    unfold new line
    rw [count_odd,ident k,ph,Bool.true_xor]
    rw [show ∀ a b c : Bool, (a ^^ b ^^ c ^^ b) = (a ^^ c) by decide,←hl]
    simp
  have eq : slice (landing a f) i (j-i) = shell a f i j := by
    apply slice_eq;intro n _
    rw [landing,show i+n+1=i+1+n by omega]
  rw [eq] at sp
  exact sp

end Device
end Tag7
