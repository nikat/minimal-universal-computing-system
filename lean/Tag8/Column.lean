module

public import Tag8.Fold

@[expose] public section

namespace Tag8.Program
variable {α : Type} [DecidableEq α] (P : Program α)

/-- At any level below the full period, the binary differences recover
the corresponding linear column of the four-way grid. -/
theorem column (c r0 : Nat) (tap : Tap)
    (source : ∀ s, s < P.slots → s%P.types=r0 → P.g (instant s c) = tap.read (P.field s))
    (k : Nat) (lo : k ≤ P.depth) (s : Nat) (hs : s < P.width k) (tag : s%P.types=r0) :
    P.fold k (instant s c) =
      if k=P.depth then tap.read (P.grid.layer k s) else tap.linear (P.grid.layer k s) := by
  by_cases eq : k=P.depth
  · subst k
    rw [P.fold_top,source s hs tag,ite_eq_left rfl];rfl
  have lt : k < P.depth := by omega
  let w := P.width k
  have sm : s < w := hs
  have hw : 0 < w := P.width_pos k
  have tag' (j) : (s+j*w)%P.types=r0 := by
    change (s+j*(P.types*4^k))%P.types=r0
    rw [← Nat.mul_assoc,Nat.mul_comm j,Nat.mul_assoc,Nat.add_mul_mod_self_left,tag]
  have t1 : (s+w)%P.types=r0 := by simpa using tag' 1
  have child : P.width (k+1) = 4*w := P.width_next k
  have ih (i : Nat) (h : i < P.width (k+1)) (z : i%P.types=r0) :=
    column c r0 tap source (k+1) lt i h z
  rw [ite_eq_right eq,← P.grid.fold k s hs,P.fold_four k lt]
  change (P.fold (k+1) (instant s c) ^^ P.fold (k+1) (instant (s+w) c) ^^
    P.fold (k+1) (instant (s+2*w) c) ^^ P.fold (k+1) (instant (s+3*w) c)) = _
  rw [ih s (by omega) tag,ih _ (by omega) t1,ih _ (by omega) (tag' 2),ih _ (by omega) (tag' 3)]
  by_cases top : k+1=P.depth
  · simp only [top,↓reduceIte]
    exact Tap.four ..
  · simp only [ite_eq_right top]
    exact Tap.four_linear ..
termination_by P.depth-k

theorem sample_mask (c s : Nat) (j : Copy α) (u : Tap)
    (source : ∀ i, i < P.slots → i%P.types=s%P.types → P.g (instant i c) = u.read (P.field i)) :
    Tag9.mask P.g (instant s c) (P.gap j) = u.linear (P.folded j s) := by
  have h := P.depth_gt j
  have le := Nat.le_of_lt h
  have dvd : P.types ∣ P.width (P.index j) := P.grid.divides _
  rw [congrFun (P.gap_fold j) (instant s c),P.fold_reduce le,
    P.column c (s%P.types) u source _ le _ (Nat.mod_lt _ (P.width_pos _))
      (Nat.mod_mod_of_dvd s dvd),ite_eq_right (Nat.ne_of_lt h)]
  rfl

theorem a_mask (s : Nat) {c : Nat} (hc : c < 256) (j : Copy α) :
    Tag9.mask P.g (instant s (2*c)) (P.gap j) =
      Tap.linear (P.folded j s) (tap (P.kind s).final c) := by
  apply P.sample_mask
  intro i hi eq
  rw [P.at_a hi hc,P.a_bit i hc,kind,kind,eq]

theorem b_mask (s : Nat) (h : P.kind s = .close) (j : Copy α) :
    Tag9.mask P.g (instant s (2*reportAt+1)) (P.gap j) = P.folded j s 14 := by
  apply P.sample_mask _ _ _ (.pick 14 false)
  intro i hi eq
  rw [P.at_b hi (by decide),P.b_bit (by rw [kind,eq];exact h)]
  rfl

end Tag8.Program
