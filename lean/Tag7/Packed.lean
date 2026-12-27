module
public import Tag7.Pascal

@[expose] public section

/-!
A binary divide-and-conquer algorithm for computing a finite prefix of
the Pascal transform. Correctness is proved pointwise. Static checks
on the 512- and 4096-bit windows then use kernel reduction.
-/
namespace Tag7.Packed

def join (d a b : Nat) := (a &&& (2^d-1)) ||| (b <<< d)

theorem join_left (a b : Nat) (h : j < d) :
    (join d a b).testBit j = a.testBit j := by
  simp [join,Nat.testBit_or,
    Nat.testBit_shiftLeft,h, Nat.not_le.mpr h]

theorem join_right (a b d i : Nat) :
    (join d a b).testBit (d+i) = b.testBit i := by
  simp [join,Nat.testBit_or,
    Nat.testBit_shiftLeft,show ¬ d+i<d by omega]

def pack (a : Bits) : Nat → Nat → Nat
  | 0, i => (a i).toNat
  | k+1, i => join (2^k) (pack a k i) (pack a k (i+2^k))

theorem pack_get (a : Bits) (k l i : Nat) (hi : i < 2^k) :
    (pack a k l).testBit i = a (l+i) := by
  induction k generalizing l i with
  | zero =>
    rw [show i=0 by omega,pack,Nat.add_zero,Nat.testBit_zero]
    cases a l <;> rfl
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    rw [pack]
    by_cases h : i < 2^k
    · rw [join_left _ _ h,ih l i h]
    rw [show i=2^k+(i-2^k) by omega, join_right,ih _ _ (by omega),Nat.add_assoc]

def matrix : Nat → Nat → Nat
  | 0, v => v &&& 1
  | k+1, v => join (2^k) (matrix k v) (matrix k (v ^^^ (v >>> (2^k))))

theorem matrix_get (v k i : Nat) (hi : i < 2^k) :
    (matrix k v).testBit i = pas v.testBit i := by
  induction k generalizing i v with
  | zero => simp [show i=0 by omega,matrix,pas]
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    rw [matrix]
    by_cases h : i < 2^k
    · rw [join_left _ _ h,ih _ _ h]
    rw [show i=2^k+(i-2^k) by omega,join_right,ih _ _ (by omega),pas_add _ ⟨k,rfl⟩]
    apply pas_eq
    intro j _
    rw [Nat.testBit_xor,Nat.testBit_shiftRight]

def trans (a : Bits) (k : Nat) : Nat := matrix k (pack a k 0)

theorem trans_get (a : Bits) (k i : Nat) (hi : i < 2^k) :
    (trans a k).testBit i = pas a i := by
  rw [trans,matrix_get _ _ _ hi]
  apply pas_eq
  intro j hj
  rw [pack_get _ _ _ _ (by omega),Nat.zero_add]

end Tag7.Packed
