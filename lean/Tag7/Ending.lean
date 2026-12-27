module
public import Tag7.Packed
public import Tag7.Gain

@[expose] public section
namespace Tag7.Meter

/-- Bounded low bit calculation, used only for checking a short suffix.
Zero is a failure return. -/
def checkLow : Nat → Nat → Nat
  | 0, _ => 0
  | k+1,v => if v%2=1 then 1 else 2*checkLow k (v/2)

theorem checkLow_ok (k v d : Nat) (ok : checkLow k v ≠ 0) :
    low (v+2^k*d) = checkLow k v := by
  induction k generalizing v with
  | zero => exact False.elim (ok rfl)
  | succ k ih =>
    rw [checkLow] at ok ⊢
    rw [Nat.pow_succ,Nat.mul_right_comm]
    split
    · exact low_odd (by omega)
    next he =>
      have hn : checkLow k (v/2) ≠ 0 := by
        rw [ite_eq_right he] at ok
        omega
      rw [show v+2^k*d*2=2*(v/2+2^k*d) by omega,low_twice,ih _ hn]

def certify (w : List Bool) (v : Nat) : Option Nat :=
  match w with
  | [] => some v
  | true::u => certify u (v+3)
  | false::u =>
    let b := checkLow 16 (v-3)
    if v < 4 ∨ b = 0 then none else certify u (v-3+12*b)

theorem certify_ok {w z v} (ok : certify w v = some z) (d : Nat) :
    read (v+2^16*d) w = z+2^16*d := by
  induction w generalizing v with
  | nil => simp [certify] at ok;rw [ok];rfl
  | cons q w ih =>
    cases q
    · simp only [certify] at ok
      split at ok
      · contradiction
      next h =>
        rw [read_one,show next (v+2^16*d) false =
          (v-3+12*checkLow 16 (v-3)) + 2^16*d by
            change bump _ = _
            rw [bump,ite_eq_right (by omega),ite_eq_right (by omega),
              show v+2^16*d-3=v-3+2^16*d by omega,
              checkLow_ok _ _ d (by omega)]
            omega]
        exact ih ok
    · change certify w (v+3) = some z at ok
      rw [read_one,show next (v+2^16*d) true = (v+3)+2^16*d by
        change v+2^16*d+3 = _; omega]
      exact ih ok

end Tag7.Meter

namespace Tag7
open Meter

def toggle (u : Bool) (c : Nat) :=
  decide (c=460 ∨ c=461 ∨ c=(if u then 481 else 452))

def sig (u : Bool) : Bits := fun i => toggle u ((224+512-i%512)%512)

def ending (u : Bool) : List Bool := slice (fun i => !(pas (sig u) i)) 0 511

theorem ending_fast (u : Bool) : ending u =
    slice (fun i => !((Packed.trans (sig u) 9).testBit i)) 0 511 := by
  apply slice_eq
  intro i hi
  rw [Packed.trans_get _ _ _ (by omega)]

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem signature_odd (u : Bool) : pas (sig u) 511 = true := by
  rw [← Packed.trans_get (sig u) 9 511 (by decide)]
  cases u <;> decide +kernel

theorem ending_certificate (u : Bool) :
    certify (ending u) (65536-loss u) = some 65537 := by
  rw [ending_fast]
  cases u <;> decide +kernel

theorem ending_ok (u : Bool) (m : Nat) (big : 4096 ≤ m) (div : m%4096=0) :
    read (16*m-loss u) (ending u) = 16*m+1 := by
  have : loss u ≤ 65536 := by cases u <;> decide
  have h := certify_ok (ending_certificate u) (m/4096-1)
  rw [show 65536-loss u+2^16*(m/4096-1)=16*m-loss u by omega,
      show 65537+2^16*(m/4096-1)=16*m+1 by omega] at h
  exact h

end Tag7
