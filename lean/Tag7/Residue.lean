module

public import Tag7.Short

@[expose] public section
namespace Tag7
open Meter

theorem quad (a f : Bits) (i : Nat) :
    parity (slice (rightBit a f) (4*i) 4) = parity (slice (pas a) (4*i) 4) := by
  have same (j : Nat) (hj : j < 4) : (4*i+j)/4=i := by omega
  have mod (j : Nat) : odd (4*i+j) = odd j := by unfold odd;rw [show (4*i+j)%2=j%2 by omega]
  simp only [show 4=3+1 by rfl, slice_last, parity_cat, parity]
  change (false ^^ (_ ^^ false) ^^ (_ ^^ false) ^^ (_ ^^ false) ^^ (_ ^^ false)) =
    (false ^^ (_ ^^ false) ^^ (_ ^^ false) ^^ (_ ^^ false) ^^ (_ ^^ false))
  simp only [rightBit,mod,same 0 (by decide),same 1 (by decide),same 2 (by decide),
    same 3 (by decide),show odd 0=false by rfl,show odd 1=true by rfl,
    show odd 2=false by rfl,show odd 3=true by rfl]
  simp [Bool.xor_left_comm,Bool.xor_comm]

theorem quad_many (a f : Bits) (n : Nat) :
    parity (slice (rightBit a f) 3072 (4*n)) = parity (slice (pas a) 3072 (4*n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,slice_cat,slice_cat, parity_cat,parity_cat,ih,
        show 3072+4*n=4*(768+n) by omega,quad]

theorem segment_stats {a : Bits} (f : Bits) (mat : Matches a)
    (bp : Dyad b) (lb : 4096 ≤ b) (la : a (b-1)=false) :
    (segment a f b).length = b-1026 ∧ parity (segment a f b) = true ∧
      value false (segment a f b) % 12 = 2 := by
  obtain ⟨hl,hp,hq⟩ := short_window mat
  have b8 := bp.mod8 (by omega)
  have len : (segment a f b).length = b-1026 := by
    rw [segment,List.length_append,slice_len,hl];omega
  have par : parity (segment a f b) = true := by
    have total := xor_pas a bp
    rw [la] at total
    have e : 3072+4*((b-3072)/4)=b := by omega
    have h := slice_cat (pas a) 0 3072 (4*((b-3072)/4))
    rw [e,Nat.zero_add] at h
    rw [h,parity_cat,hq] at total
    rw [segment,parity_cat,hp,show b-3072=4*((b-3072)/4) by omega,quad_many]
    simpa using total
  refine ⟨len,par,?_⟩
  have h := residue (v:=enter false) (by unfold Valid enter; decide) (segment a f b)
  rw [len,par] at h
  change (value false (segment a f b)+3*(b-1026))%12 = 8 at h
  omega

end Tag7
