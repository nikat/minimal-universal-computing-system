module
public import Tag7.Gaps

@[expose] public section
namespace Tag7
open Seven Seven.Letter

abbrev Padding := Nat → Nat
abbrev Blocks := Nat → Word
abbrev Levels := Nat → Nat

def strip (z' : Padding) (i : Nat) : Nat → Word
  | 0 => []
  | n+1 => cell (z' i) ++ strip z' (i+1) n

def band (z' : Padding) (i j : Nat) := strip z' i (j-i)

def rack (L : Nat) (z' : Padding) (v : Blocks) (i s : Nat) : Nat → Word
  | 0 => band z' i L
  | n+1 => band z' i (gap s) ++ (v s ++ rack L z' v (gap s) (s+1) n)

theorem band_start (z' : Padding) {i j} (h : i<j) : ∃ r, band z' i j = C++r := by
  rw [band,show j-i=j-i-1+1 by omega,strip,cell,List.append_assoc]
  exact ⟨_,rfl⟩

theorem rack_start (z' : Padding) (v : Blocks) {L i s n : Nat} (lo : i < gap s) (fit : gap (s+n) < L) :
    ∃ r, rack L z' v i s n = C++r := by
  cases n with
  | zero => rw [Nat.add_zero] at fit; rw [rack];exact band_start _ (by omega)
  | succ n =>
    obtain ⟨r,h⟩ := band_start z' lo
    rw [rack,h,List.append_assoc]
    exact ⟨_,rfl⟩

theorem band_clean (z' i j) : Clean (band z' i j) := by
  unfold band
  generalize j-i=n
  induction n generalizing i with
  | zero => exact ⟨by simp [strip],by simp [strip]⟩
  | succ n ih =>
    rw [strip]
    exact Clean.cat (by simp [Clean,cell,C,prod]) (ih _)

theorem rack_clean (L z') (v : Blocks) (i s n) (h : ∀ j, s ≤ j → j < s+n → Clean (v j)) :
    Clean (rack L z' v i s n) := by
  induction n generalizing i s with
  | zero => exact band_clean ..
  | succ n ih =>
    rw [rack]
    exact (band_clean ..).cat ((h _ (by omega) (by omega)).cat
      (ih _ _ (fun j h1 h2 => h j (by omega) (by omega))))

theorem rack_congr (L : Nat) {z' a : Padding} {v u : Blocks} (i s n)
    (fit : gap (s+n) < L)
    (h : ∀ j, j < L → z' j = a j) (eq : ∀ j, s ≤ j → j < s+n → v j = u j) :
    rack L z' v i s n = rack L a u i s n := by
  have bands (x y : Nat) (h1 : y≤L) : band z' x y = band a x y := by
    unfold band
    generalize hlen : y-x = m
    induction m generalizing x with
    | zero => rfl
    | succ m ih => rw [strip,strip,h _ (by omega),ih _ (by omega)]
  induction n generalizing i s with
  | zero => exact bands _ _ (Nat.le_refl _)
  | succ n ih =>
    have := gap_le (Nat.le_add_right s (n+1))
    rw [rack,rack,bands i _ (by omega),eq _ (by omega) (by omega),ih _ _ (by
      rw [show s+1+n=s+(n+1) by omega];exact fit) (fun j hj hj' => eq _ (by omega) (by omega))]

theorem after_e (q : Bool) (n : Nat) :
    exitBit q (List.replicate n e) = (q ^^ odd n) := by
  induction n generalizing q with
  | zero => cases q <;> rfl
  | succ n ih =>
    rw [List.replicate_succ,exitBit,ih]
    by_cases he : n%2=1
    · simp [odd,he,show (n+1)%2≠1 by omega]
    · simp [odd,he,show (n+1)%2=1 by omega]

theorem cell_exit (q : Bool) (n : Nat) :
    exitBit q (cell n) = (q ^^ odd n) := by
  rw [cell,exit_append,show exitBit q C=q by cases q <;> rfl,after_e]

theorem cell_F (q : Bool) (n : Nat) : F q (cell n) = F q C := by
  have h (k : Bool) : F k (List.replicate n e) = [] := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,consF,ih]; cases k <;> rfl
  rw [cell,splitF,h,List.append_nil]

def count (q p : Bool) := 2-q.toNat-p.toNat
theorem count_odd (q p : Bool) : odd (count q p) = (q ^^ p) := by
  cases q <;> cases p <;> rfl

theorem cell_live (q p : Bool) (n : Nat) :
    Triple q p p (cell n) (q ^^ odd n) (!p) (!p) (cell (count q p)) := by
  refine ⟨cell_exit ..,?_,?_,?_⟩
  all_goals rw [cell_F];cases q <;> cases p <;> rfl

theorem cell_dying (q p : Bool) (n : Nat) :
    Triple q p (!p) (cell n) (q ^^ odd n) (!p) p (Spine.fallout q p) := by
  have h := Spine.projectC q p
  refine ⟨cell_exit ..,?_,?_,?_⟩
  · rw [cell_F];exact h.mid
  · rw [cell_F];exact h.last
  · rw [cell_F];exact h.result

theorem odd_next (i : Nat) : odd (i+1) = !odd i := by
  unfold odd; by_cases h : i%2=1
  · simp [h,show (i+1)%2 ≠ 1 by omega]
  · simp [h,show (i+1)%2 = 1 by omega]

end Tag7
