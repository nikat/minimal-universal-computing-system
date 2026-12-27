module

public import Tag8.Clock

@[expose] public section

/-!
# Computing the initial clock

Store the finite prefix of a stream in a natural number, least recent
bit last. One XOR with a right shift takes the next row of the difference
triangle. Only the low bit of each row is needed to build the queue.
-/

namespace Tag8
open Tag9 (Mask delta differences mask)

def packRow (g : Mask) (t : Int) : Nat → Nat
  | 0 => 0
  | n+1 => 2*packRow g (t-1) n + Eight.bit (g t)

def triangle (x : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => x.testBit 0 :: triangle (x ^^^ (x >>> 1)) n

theorem packRow_at (g : Mask) (t : Int) {n i : Nat} (h : i < n) :
    (packRow g t n).testBit i = g (t-i) := by
  induction n generalizing i t with
  | zero => omega
  | succ n ih =>
    rw [packRow]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero,Int.natCast_zero,Int.sub_zero]
      cases g t <;> simp [Eight.bit,Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ]
      have cut : (2*packRow g (t-1) n + Eight.bit (g t))/2 = packRow g (t-1) n := by
        unfold Eight.bit;split <;> omega
      rw [cut,ih (t-1) (by omega),show t-1-i = t-↑(i+1) by omega]

theorem triangle_at (g : Mask) (t : Int) {x n i : Nat} (lt : i < n)
    (bits : ∀ j, j < n → x.testBit j = g (t-j)) :
    (triangle x n)[i]? = some (differences i g t) := by
  induction n generalizing g i x with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [triangle,List.getElem?_cons_zero,bits 0 (by omega)]
      simp [differences]
    | succ i =>
      rw [triangle,List.getElem?_cons_succ,differences]
      apply ih _ (by omega)
      intro j hj
      rw [Nat.testBit_xor,Nat.testBit_shiftRight,bits _ (by omega),bits _ (by omega),delta,
          show t-↑(1+j) = t-j-1 by omega]

def initialBits (g : Mask) (L : Nat) : Array Bool :=
  (triangle (packRow (delta g) 0 (L+1)) (L+1)).toArray

-- Pass the computed array to the lookup function once per word.
def fromBits (bits : Array Bool) : Line := fun i => bits[i]?.getD false

theorem initialLine_eq (g : Mask) (L i : Nat) (h : i ≤ L) :
    fromBits (initialBits g L) i = mask g 0 i := by
  unfold fromBits initialBits
  rw [List.getElem?_toArray,triangle_at (delta g) 0 (by omega)
    (fun _ hj => packRow_at _ _ hj)]
  rfl

end Tag8
