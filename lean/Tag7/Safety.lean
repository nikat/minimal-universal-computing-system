module
public import Tag7.Physical

@[expose] public section
namespace Tag7
open Seven Seven.Letter

theorem Early.append {q w} (h : Early q w) (r : Word) : Early q (w ++ r) := by
  by_cases he : r = []
  · simpa [he]
  have hw : w ≠ [] := by intro e; simp [Early,e,F] at h
  have hx : F q w ≠ [] := by
    conv => lhs; rw [← List.dropLast_concat_getLast hw,splitF]
    simp [show F q w.dropLast ≠ [] from h]
  unfold Early
  rw [List.dropLast_append_of_ne_nil he,splitF]
  simp [hx]

def Contains (w : Word) := ∃ l r, w = l ++ (C ++ r)
theorem Contains.before {w} (h : Contains w) (v : Word) : Contains (v ++ w) := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨v++l,r,by rw [List.append_assoc]⟩
theorem Contains.after {w} (h : Contains w) (v : Word) : Contains (w ++ v) := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨l,r++v,by simp [List.append_assoc]⟩

theorem Contains.ready {w} (h : Contains w) (u p k : Bool) :
    Early u w ∧ Early p (F u w) ∧ Early k (F p (F u w)) := by
  obtain ⟨l,r,rfl⟩ := h
  simp only [splitF]
  refine ⟨Early.prepend _ (Early.append ?_ _),Early.prepend _ (Early.append ?_ _),
          Early.prepend _ (Early.append ?_ _)⟩
  all_goals
    generalize exitBit u l = q
    try generalize exitBit p (F u l) = i
    try generalize exitBit k (F p (F u l)) = j
    unfold Early
    cases q <;> first | decide | (cases i <;> first | decide | (cases j <;> decide))

theorem few {w : Word} (h : (scan 0 w).length < 3) : quietWord w := by
  unfold quietWord decode
  split
  · cases he : scan 0 w with
    | nil => rfl
    | cons x r =>
      rw [he,List.length_cons] at h
      simp [readValue,show ¬ 2 ≤ r.length by omega]
  · rfl

theorem no_close {v : Word} (hv : D ∉ v) (n : Nat) : scan n v = [] := by
  induction v generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at hv
    cases x <;> first | exact False.elim (hv.1 rfl) | (simp [scan,ih hv.2])

theorem scan_off {v : Word} (hv : D ∉ v) (n : Nat) (u : Word) :
    scan n (u ++ v) = scan n u := by
  induction u generalizing n with
  | nil => exact no_close hv n
  | cons x xs ih => cases x <;> simp [scan,ih]

theorem scan_back (n : Nat) (u v : Word) :
    (scan 0 v).length ≤ (scan n (u ++ v)).length := by
  -- Increasing the pending count can only add a first entry.
  suffices ∀ m, (scan 0 v).length ≤ (scan m (u ++ v)).length from this n
  have mono (m : Nat) : (scan 0 v).length ≤ (scan m v).length := by
    suffices ∀ a b, a ≤ b → (scan a v).length ≤ (scan b v).length from this _ m (by omega)
    induction v with
    | nil => intros;exact Nat.le_refl _
    | cons x s ih =>
      intro a1 b1 le
      cases x <;> simp only [scan] <;> first
      | apply ih; omega
      | simp only [List.length_append]; split <;> split <;> simp <;> omega
  induction u with
  | nil => exact mono
  | cons x xs ih =>
    intro m
    cases x <;> simp only [List.cons_append,scan] <;> first
    | apply ih
    | rw [List.length_append]; exact Nat.le_trans (ih 0) (Nat.le_add_left _ _)


theorem sparse {u : Bool} {w : Word} (clean : Clean w) (h : (scan 0 w).length < 3) :
    Masked u w := by
  rintro l r rfl _
  have hl : G ∉ l := fun h => clean.2 (List.mem_append_left _ h)
  have off : D ∉ F u l := avoids G D (by intro c; cases c <;> decide) _ _ hl
  apply few
  rw [scan_off off]
  exact Nat.lt_of_le_of_lt (scan_back 0 l r) h

/-- One rule for the interior of every three-sweep command, including
the command that removes the last clock cell. The two boundary words
are checked by the caller. No equality of the second and third lanes is assumed. -/
theorem command {u p k w j out} (tr : Triple u p k w p k j out)
    (clean : Clean w) (cell : Contains w)
    (guard : (∃ r, w = C ++ r) ∨ (scan 0 w).length < 3) :
    Move quietWord (cut u w) (cut j out) := by
  obtain ⟨h1,h2,h3⟩ := cell.ready u p k
  apply physical tr clean h2 h3
  rcases guard with ⟨r,rfl⟩ | fewGroups
  · exact cell_start u r
  · exact (sweep (sparse clean fewGroups) h1).2

theorem fromCell {u p k w j out} (tr : Triple u p k w p k j out)
    (clean : Clean w) (start : ∃ r, w = C ++ r) :
    Move quietWord (cut u w) (cut j out) := by
  obtain ⟨r,eq⟩ := start
  exact command tr clean ⟨[],r,eq⟩ (.inl ⟨r,eq⟩)

theorem through {u p k w j out} (tr : Triple u p k w p k j out)
    (clean : Clean w) (cell : Contains w) (h : (scan 0 w).length < 3) :
    Goes (cut u w) (cut j out) :=
  ⟨(sweep (sparse clean h) (cell.ready u p k).1).1, command tr clean cell (.inr h)⟩

theorem Clean.cat {w v} (a1 : Clean w) (a2 : Clean v) : Clean (w ++ v) := by
  simp_all [Clean]

theorem Clean.clear {w} (hc : Clean w) : w.any banned=false := by
  apply List.any_eq_false.mpr
  intro x hx
  cases x <;> first | decide | exact (hc.1 hx).elim | exact (hc.2 hx).elim

end Tag7
