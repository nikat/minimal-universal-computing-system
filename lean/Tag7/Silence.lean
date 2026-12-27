module
public import Tag7.Sentinels

@[expose] public section
namespace Tag7
open Seven Seven.Letter

theorem clock_silent (z' : Padding) (i j : Nat) : a ∉ band z' i j := by
  unfold band
  generalize j-i=n
  induction n generalizing i with
  | zero => simp [strip]
  | succ n ih => simp [strip,ih,cell,C,prod]

theorem scan_no_new (v w : Word) (n : Nat) (h : a ∉ w) :
    (scan n (v++w)).length ≤ 1 + (scan n v).length := by
  induction v generalizing n with
  | nil => exact scan_few w h n
  | cons x v ih =>
    cases x <;> simp only [List.cons_append,scan,List.length_append] <;>
      first | exact ih _ | (have := ih 0;omega)

theorem residue_ok (H : Nat) (i : Nat) : Bare (residue H i) := by
  match i with
  | 0 => simp [Bare,residue,W,prod]
  | 1 => exact (bare_block _).proj _
  | _+2 => simp [Bare,residue]

theorem mid_no_a (q : Bool) (n : Nat) : a ∉ F q (block n) := by
  apply avoids b a (by intro c;cases c <;> decide)
  unfold block
  generalize 2^n=m
  induction m <;> simp [tiles,W,prod, *]

theorem other_residue (H i : Nat) (hi : i > 0) : a ∉ residue H i := by
  match i with
  | 0 => omega
  | 1 => exact mid_no_a _ _
  | _+2 => simp [residue]

theorem rack_no_a (L z') (v : Blocks) (i s n) (h : ∀ j, s ≤ j → j<s+n → a ∉ v j) :
    a ∉ rack L z' v i s n := by
  induction n generalizing i s with
  | zero => exact clock_silent _ _ _
  | succ n ih =>
    rw [rack]
    simp only [List.mem_append,not_or]
    exact ⟨clock_silent _ _ _,h _ (by omega) (by omega),
      ih _ _ (fun j hj hj' => h _ (by omega) (by omega))⟩

theorem oneRow {L i z' n} (v : Blocks) (h : ∀ j, 0<j → j<n → a ∉ v j)
    (bare : D ∉ v 0) : (scan 0 (rack L z' v i 0 n)).length < 3 := by
  cases n with
  | zero => exact Nat.lt_of_le_of_lt (scan_few _ (clock_silent _ _ _) _) (by decide)
  | succ n =>
    rw [rack,scan_ignore _ _ (clock_silent _ _ _)]
    obtain ⟨m,hm⟩ := scan_open _ (rack L z' v (gap 0) 1 n) bare 0
    rw [hm]
    exact Nat.lt_of_le_of_lt (scan_few _ (rack_no_a _ _ _ _ _ _
      (fun j hj hj' => h _ (by omega) (by omega))) _) (by decide)

theorem finalPower (H : Nat) (q : Bool) :
    Triple q false false (residue H 1) q false false (block (2+4*H)) := by
  have x := back_update false q (4+4*H) (by omega)
  have y := back_update false false (3+4*H) (by omega)
  rw [show shift (4+4*H) (!false) = 3+4*H by simp [shift]] at x
  rw [show shift (3+4*H) (!false) = 2+4*H by simp [shift]] at y
  unfold residue
  exact ⟨x.second,by rw [x.result,y.first],by rw [x.result,y.second],by rw [x.result,y.result]⟩

end Tag7
