module
public import Tag7.Gain

@[expose] public section
namespace Tag7

theorem residue24 (i : Nat) : 2^(4+2*i)%24 = 16 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 4+2*(i+1) = 4+2*i+2 by omega,Nat.pow_add,Nat.mul_mod,ih]

structure Sizing (B y : Nat) where
  S : Shape
  len : S.B=B
  wide : y+100000<S.m
  offset : S.H=32*B*S.r
  large : 262144*B≤S.r
  c : Scale S

/-- The least nonnegative n such that 4^n is larger than a. -/
def grow (a : Nat) := if a=0 then 0 else a.log2/2+1

theorem grow_room (a : Nat) : a<2^(2*grow a) := by
  by_cases h : a=0
  · rw [h];decide
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold grow;rw [ite_eq_right h];omega))

/-- Construct an even-exponent clock. The spacing keeps the modified
blocks far inside each half, whether or not the first size fits. -/
def sizing {B : Nat} (hB : Dyad B) (lb : 4096 ≤ B) (y : Nat) : Sizing B y := by
  let t := B.log2
  have bt : B=2^t := by
    unfold t;obtain ⟨e,he⟩ := hB;rw [he,Nat.log2_two_pow]
  let small := 2*(32*B*(262144*B))
  let n := grow ((y+100000)/small)
  let r := 262144*B*2^(2*n)
  let H := 32*B*r
  have hp : 0 < 2^(2*n) := Nat.two_pow_pos _
  have hbr : 262144*B ≤ r := Nat.le_mul_of_pos_right _ hp
  have hy : y+100000 < 2*H := by
    have h : 0<small := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
    have lt := (Nat.div_lt_iff_lt_mul h).mp (grow_room ((y+100000)/small))
    rw [Nat.mul_comm _ small] at lt
    unfold H r
    rw [←Nat.mul_assoc (32*B),←Nat.mul_assoc 2]
    exact lt
  have hH : 4*r ≤ H := Nat.mul_le_mul_right r (by omega)
  have rp : r = 2^(18+t+2*n) := by
    rw [Nat.pow_add,Nat.pow_add,←bt]
  have Hp : H = 2^(5+t+(18+t+2*n)) := by
    rw [Nat.pow_add,Nat.pow_add,←bt,←rp]
  let S : Shape := {
    B, r, H, small := lb, bp := ⟨_,bt⟩, rp := ⟨_,rp⟩, hp := ⟨_,Hp⟩, br := by omega,
    room := hH
    div := ⟨16*B,by unfold H;rw [Nat.mul_right_comm 2 r,← Nat.mul_assoc 2 16 B]⟩
    divides := ⟨262144*2^(2*n),by unfold r;rw [Nat.mul_comm 262144 B,Nat.mul_assoc]⟩
  }
  refine ⟨S,rfl,hy,rfl,hbr,?_⟩
  have hc : 16*S.m=2^(4+2*(12+t+n)) := by
    change 16*(2*H) = _
    rw [←Nat.mul_assoc,Hp,show 16*2=2^5 by rfl,←Nat.pow_add]
    congr 1;omega
  refine ⟨4+2*(12+t+n),by omega,hc.symm,by rw [hc,residue24],9+t,?_⟩
  rw [show 2^(9+t+2)=2048*B by
        rw [show 9+t+2=11+t by omega,Nat.pow_add,←bt]]
  change 8*(2048*B) ≤ (r-B)/2 ∧ 8*(2*(32*B*r)) ≤ 2048*B*((r-B)/2)
  constructor
  · omega
  have hh := Nat.mul_le_mul_left B (show r ≤ 4*((r-B)/2) by omega)
  rw [Nat.mul_left_comm B 4] at hh
  rw [Nat.mul_assoc 32,Nat.mul_assoc 2048]
  omega

end Tag7
