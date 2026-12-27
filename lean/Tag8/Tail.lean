module

public import Tag8.Data

@[expose] public section

namespace Tag8
open Eight Eight.Letter

def bs (n : Nat) := List.replicate n b

theorem oddB (n : Nat) :
    exitBit false (bs (n*2+1)) = true ∧ F false (bs (n*2+1)) = tiles (n+1) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul]
    change exitBit false (bs (n*2+1)) = true ∧ W ++ F false (bs (n*2+1)) = _
    rw [ih.2]; exact ⟨ih.1,rfl⟩

theorem halve (n : Nat) :
    Walk quietWord (bs ((n+2)*2-1)) (cut true (tiles (n+2))) := by
  rw [show (n+2)*2-1 = n*2+1+2 by omega]
  have h := pending (bs (n*2+1)) W (by decide) (.inr (by simp [bs,W,prod]))
  rw [(oddB n).1,(oddB n).2] at h
  exact .push rfl rfl h

theorem oddLane (n : Nat) : F true (tiles n) = bs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tiles,splitF,show exitBit true W = true by rfl,ih,data_first.2]
    rfl

theorem shrink (n : Nat) :
    Walk quietWord (cut true (tiles (n+2))) (bs (n+1)) := by
  have h := pending (cut true (tiles (n+1))) [b] (by decide)
    (.inl ⟨b,by simp,rfl⟩)
  have he : exitBit false (cut true (tiles (n+1))) = true := evenTiles true (n+1)
  have hf : F false (cut true (tiles (n+1))) = bs (n+1) := oddLane (n+1)
  rw [he,hf] at h
  have no : D ∉ tiles (n+2) := by
    generalize n+2 = m
    induction m with
    | zero => simp [tiles]
    | succ m ih => simp [tiles,W,prod,ih]
  refine .push (quietCut no _) rfl (.push (mismatch 5 ?_) rfl (.push (mismatch 3 ?_) rfl
    (.push (mismatch 1 ?_) rfl (.push (mismatch 0 ?_) rfl ?_))))
  all_goals try exact fun h => nomatch h
  simpa [cut,tiles,W,prod] using h

theorem exhaustion (j : Nat) :
    Walk quietWord (bs (2^(j+1)-1)) [b] ∧ step [b] = none := by
  refine ⟨?_,rfl⟩
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    rw [Nat.pow_succ]
    have hp : 2 ≤ 2^(j+1) := by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos j; omega
    generalize 2^(j+1) = m at *
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ n => exact (halve n).trans ((shrink n).trans ih)
end Tag8
