module

public import Tag8.Local.Counts

@[expose] public section

/-!
# A third independent direction killed by the third power

An eraser e and a letter b with production [e] already give two directions.
If no other production consists solely of e and b, a block containing any
other letter has a forced alignment in both words. Its contribution to the
selected output can then be computed by weighting its multiplicity.
-/

namespace Tag8.Local
variable {n : Nat} {P : Table n} {e b : Fin n}

/-- Membership in the two-letter subalphabet. -/
def small (e b : Fin n) (w : List (Fin n)) := ∀ i ∈ w, i=e ∨ i=b

theorem select_append (q : Bool) (u v : List (Fin n)) :
    ∃ r, select q (u++v) = select q u ++ select r v := by
  induction u generalizing q with
  | nil => exact ⟨q,rfl⟩
  | cons a l ih =>
    obtain ⟨r,hr⟩ := ih (!q)
    exact ⟨r,by cases q <;> simp [select] at * <;> rw [hr]⟩

theorem both {u : List (Fin n)} (even : small e b (select false u))
    (odd : small e b (select true u)) : small e b u := by
  induction u with
  | nil => simp [small]
  | cons a u ih =>
    simp only [select,Bool.false_eq_true,↓reduceIte] at even odd
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact even _ (by simp)
    · exact ih odd (fun i hi => even i (by simp [hi])) x hx

theorem small_append {u v : List (Fin n)} :
    small e b (u++v) ↔ small e b u ∧ small e b v := by
  simp [small];grind

theorem one_letter {v : List (Fin n)} (h : v.flatMap P = [e]) : ∃ i, P i = [e] := by
  induction v with
  | nil => contradiction
  | cons a v ih =>
    rw [List.flatMap_cons] at h
    cases eq : P a with
    | nil => apply ih; simpa [eq] using h
    | cons x xs =>
      refine ⟨a,?_⟩
      simp [eq] at h
      rw [eq,h.1,h.2.1]

/-- Every other production has a letter outside the pair. -/
def mixed (P : Table n) (e b : Fin n) := ∀ i, small e b (P i) → i=e ∨ i=b

theorem only {u : List (Fin n)} {q} (h : mixed P e b)
    (hv : small e b (sweep P q u)) : small e b (select q u) := by
  intro i hi
  exact h i (fun j hj => hv j (List.mem_flatMap.mpr ⟨i,hi,hj⟩))

instance (e b : Fin n) (w : List (Fin n)) : Decidable (small e b w) := by
  unfold small;infer_instance

def weight (P : Table n) (e b i : Fin n) :=
  if small e b (select false (P i)) then (sweep P false (P i)).length
  else (sweep P true (P i)).length

theorem weight_e (erase : P e = []) : weight P e b e = 0 := by
  unfold weight;rw [erase];split <;> rfl

theorem weight_b (erase : P e = []) (delay : P b = [e]) : weight P e b b = 0 := by
  unfold weight;rw [delay];split <;> simp [sweep,select,erase]

theorem fixed (erase : P e = []) (delay : P b = [e]) (h : mixed P e b)
    (i : Fin n) (q : Bool) (ok : small e b (select q (P i))) :
    (sweep P q (P i)).length = weight P e b i := by
  unfold weight
  split
  next good =>
    cases q with
    | false => rfl
    | true =>
      rcases h i (both good ok) with rfl | rfl
      · rw [erase];rfl
      · rw [delay];simp [sweep,select,erase]
  next bad => cases q with
    | false => contradiction
    | true => rfl

theorem fixed_sum (erase : P e = []) (delay : P b = [e]) (h : mixed P e b)
    (u : List (Fin n)) (q : Bool) (ok : small e b (select q (u.flatMap P))) :
    (sweep P q (u.flatMap P)).length = (u.map (weight P e b)).sum := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨r,hr⟩ := select_append q (P a) (u.flatMap P)
    rw [List.flatMap_cons,hr,small_append] at ok
    rw [sweep,List.flatMap_cons,hr,List.flatMap_append,List.length_append,
      List.map_cons,List.sum_cons]
    rw [← fixed erase delay h a q ok.1,← ih r ok.2];rfl

theorem outside {u v : List (Fin n)} (erase : P e = []) (delay : P b = [e])
    (h : mixed P e b) (hu : sweep P false (u.flatMap P) = [e])
    (hv : sweep P false (v.flatMap P) = [e,e]) :
    ∃ i, i ≠ e ∧ i ≠ b ∧ at13 (col u) i ≠ at13 (col v) i := by
  have len1 := fixed_sum erase delay h u false (only h (by rw [hu];simp [small]))
  have len2 := fixed_sum erase delay h v false (only h (by rw [hv];simp [small]))
  rw [hu,← dot_col] at len1
  rw [hv,← dot_col] at len2
  apply Classical.byContradiction
  intro bad
  have eq (i : Fin n) : at13 (col u) i * at13 (weight P e b) i =
      at13 (col v) i * at13 (weight P e b) i := by
    by_cases he : i=e
    · subst i; simp [at13,weight_e erase,show red 0=0 by rfl,Fin.mul_zero]
    by_cases hb : i=b
    · subst i; simp [at13,weight_b erase delay,show red 0=0 by rfl,Fin.mul_zero]
    rw [show at13 (col u) i = at13 (col v) i from
      Classical.byContradiction (fun ne => bad ⟨i,he,hb,ne⟩)]
  have sum : dot13 (at13 (col u)) (at13 (weight P e b)) =
      dot13 (at13 (col v)) (at13 (weight P e b)) := by
    unfold dot13;rw [funext eq]
  rw [dot_mod,dot_mod,← len1,← len2] at sum
  exact (by decide : red 1 ≠ red 2) sum

def killed (P : Table n) (x : Vec n) := M P (M P (M P x)) = fun _ => 0

theorem thin {i : Fin n} (erase : P e = []) (delay : P b = [e])
    (ok : small e b (P i)) : killed P (basis i) := by
  have empty (w : List (Fin n)) (h : small e b w) : (w.flatMap P).flatMap P = [] := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      have he := ih (fun a ha => h a (by simp [ha]))
      rcases h x (by simp) with rfl | rfl <;> simp [erase,delay,he]
  unfold killed basis
  rw [M_col,M_col,M_col,List.flatMap_singleton,empty _ ok];rfl

theorem alignment {C W : List (Fin n)} (h : Identities P e C W) :
    ∃ b z, b ≠ e ∧ killed P (basis e) ∧ killed P (basis b) ∧ killed P z ∧
      ∃ i, i ≠ e ∧ i ≠ b ∧ z i ≠ 0 := by
  have u : sweep P false ((V P C false).flatMap P) = [e] := (halves h false).1
  have v : sweep P false ((V P C true).flatMap P) = [e,e] := (halves h true).1
  obtain ⟨b,delay⟩ := one_letter (P:=P) u
  have ne : b ≠ e := by rintro rfl;rw [h.erase] at delay;contradiction
  have ke := thin h.erase delay (i:=e) (by rw [h.erase];simp [small])
  have kb := thin h.erase delay (i:=b) (by rw [delay];simp [small])
  by_cases mix : mixed P e b
  · obtain ⟨i,ie,ib,hi⟩ := outside h.erase delay mix u v
    refine ⟨b,fun j => at13 (col (V P C false)) j - at13 (col (V P C true)) j,
      ne,ke,kb,?_,i,ie,ib,?_⟩
    · unfold killed
      have eq : M P (M P (at13 (col (V P C false)))) = M P (M P (at13 (col (V P C true)))) := by
        change iter (M P) 2 (at13 (col (V P C false))) = iter (M P) 2 (at13 (col (V P C true)))
        rw [iter_mod,iter_mod]
        exact congrArg at13 (equal_counts h)
      rw [M_diff,M_diff,eq]
      simp only [Fin.sub_self,M_zero]
    · intro diff; apply hi;grind
  · obtain ⟨i,notAll⟩ := Classical.not_forall.mp mix
    have ok : small e b (P i) := Classical.byContradiction fun hn => notAll fun hx => (hn hx).elim
    have ie : i ≠ e := fun he => notAll fun _ => .inl he
    have ib : i ≠ b := fun hb => notAll fun _ => .inr hb
    exact ⟨b,basis i,ne,ke,kb,thin h.erase delay ok,i,ie,ib,by rw [basis_at,ite_eq_left rfl];decide⟩

end Tag8.Local
