module

public import Tag8.Local.Orbit

@[expose] public section

/-! Count vectors by writing their coordinates as base-13 digits. -/

namespace Tag8.Local

theorem length_le {α : Type} [DecidableEq α] {s t : List α}
    (nodup : s.Nodup) (sub : ∀ a ∈ s, a ∈ t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nodup
    have ha := sub a (by simp)
    have le : s.length ≤ (t.erase a).length := by
      apply ih nd
      intro b hb
      rw [List.mem_erase_of_ne (show b ≠ a by rintro rfl;contradiction)]
      exact sub b (by simp [hb])
    rw [List.length_erase_of_mem ha] at le
    have pos := List.length_pos_of_mem ha
    rw [List.length_cons];omega

theorem pigeon {a b : Nat} (f : Fin a → Fin b) (h : Function.Injective f) : a ≤ b := by
  have nd : ((List.finRange a).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (h eq)) (List.nodup_finRange a))
  have le := length_le (t:=List.finRange b) nd (fun i _ => List.mem_finRange i)
  simpa using le

def tail {n : Nat} (v : Vec (n+1)) : Vec n := fun i => v i.succ

def code : {n : Nat} → Vec n → Fin (13^n)
  | 0, _ => ⟨0,by decide⟩
  | n+1, v => ⟨(v 0).val + 13*(code (tail v)).val,by
      rw [Nat.pow_succ]
      have := (code (tail v)).isLt
      have := (v 0).isLt
      omega⟩

def digits : {n : Nat} → Fin (13^n) → Vec n
  | 0, _ => Fin.elim0
  | n+1, m => Fin.cases (red m.val)
      (digits (n:=n) ⟨m.val/13,by have := Nat.lt_of_lt_of_eq m.isLt (Nat.pow_succ 13 n);omega⟩)

theorem code_digits {n : Nat} (m : Fin (13^n)) : code (digits m) = m := by
  induction n with
  | zero => apply Fin.ext;omega
  | succ n ih =>
    let k : Fin (13^n) := ⟨m.val/13,by have := Nat.lt_of_lt_of_eq m.isLt (Nat.pow_succ 13 n);omega⟩
    have t : tail (digits m) = digits k := by funext i;rw [tail,digits];rfl
    have head : digits m 0 = red m.val := by rw [digits];rfl
    apply Fin.ext
    rw [code]
    simp only [head,t,ih]
    change m.val%13+13*(m.val/13) = m.val
    omega

theorem code_inj {n : Nat} : Function.Injective (code (n:=n)) := by
  intro x y h
  induction n with
  | zero => funext i;exact Fin.elim0 i
  | succ n ih =>
    have eq := congrArg Fin.val h
    rw [code,code] at eq
    simp only at eq
    have first : x 0 = y 0 := by
      apply Fin.ext
      have := (x 0).isLt
      have := (y 0).isLt
      omega
    have rest : tail x = tail y := by
      apply ih;apply Fin.ext
      rw [first] at eq;omega
    funext i
    cases i using Fin.cases with
    | zero => exact first
    | succ j => exact congrFun rest j

theorem size {n : Nat} {f : Vec 8 → Vec n} (inj : Function.Injective f) : 8 ≤ n := by
  let g := fun k : Fin (13^8) => code (f (digits k))
  have le : 13^8 ≤ 13^n := by
    apply pigeon g
    intro i j h
    have eq := congrArg code (inj (code_inj h))
    rwa [code_digits,code_digits] at eq
  exact Nat.le_of_not_lt (fun h => Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) h) le)

theorem bound {n : Nat} {P : Table n} {e : Fin n} {C W : List (Fin n)}
    (h : Identities P e C W) : 8 ≤ n := by
  obtain ⟨i,hi⟩ := nonzero (w:=C++[e]) (by simp)
  obtain ⟨j,hj⟩ := nonzero h.nonempty
  obtain ⟨x,hx,ax⟩ := normalize P 3 6 _ i hi (clock_counts h)
  obtain ⟨y,hy,ay⟩ := normalize P 2 5 _ j hj (data_counts h)
  obtain ⟨b,z,ne,ke,kb,kz,off⟩ := alignment h
  exact size (independent hx (P:=P) ax hy ay ne ke kb kz off)

end Tag8.Local
