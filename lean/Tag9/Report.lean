module

public import Tag9.Data

@[expose] public section

namespace Tag9
open Nine Nine.Letter

theorem valuation_spec (r m fuel : Nat) (h : r < fuel) :
    valuation fuel (2^r * (2*m+1)) = r := by
  induction r generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f => simp [valuation]
  | succ r ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [Nat.pow_succ,Nat.mul_comm (2^r),Nat.mul_assoc,valuation,ite_eq_left (by omega),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),ih f (by omega)]

theorem scan_tiles (m n : Nat) (rest : Word) :
    scan m (tiles n ++ rest) = scan (m+5*n) rest := by
  induction n generalizing m with
  | zero => simp [tiles]
  | succ n ih =>
    rw [tiles,List.append_assoc]
    change scan (m+5) (tiles n ++ rest) = _
    rw [ih,show m+5+5*n = m+5*(n+1) by omega]

theorem readPacked {H r m : Nat} {rest : List Nat}
    (size : 2 ≤ rest.length) (even : rest.length % 2 = 0)
    (zeros : rest.all (· == 10) = true)
    (packed : H+2 = 2^r * (2*m+1)) : readValue 20 (5 * 2^(6+4*H)) rest = some r := by
  have bound : r < 2^r * (2*m+1) := by
    have h := Nat.lt_two_pow_self (n := r)
    exact Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ (by omega))
  have val : valuation (H+2) (H+2) = r := by
    rw [packed]; exact valuation_spec _ _ _ bound
  simp [readValue,
    Nat.log2_two_pow,size,even,zeros,show 6+4*H-6 = 4*H by omega,val]

theorem report {w : Word} {H r m : Nat} {rest : List Nat}
    (head : w.head? = some A) (visible : w.any banned = false)
    (groups : scan 0 w = 20 :: (5 * 2^(6+4*H)) :: rest)
    (size : 2 ≤ rest.length) (even : rest.length % 2 = 0)
    (zeros : rest.all (· == 10) = true)
    (packed : H+2 = 2^r * (2*m+1)) : decode w = some r := by
  unfold decode
  rw [ite_eq_left ⟨head,visible⟩,groups]
  exact readPacked size even zeros packed
end Tag9
