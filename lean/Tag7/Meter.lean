module

public import Init

@[expose] public section

/-!
# Extinction of an odd clock

The child's lane word has a nonlinear substitution, but a scalar scan
of that word is related to the scan of its parent by an affine equality.
-/
namespace Tag7.Meter

def low (v : Nat) : Nat :=
  if v = 0 then 0 else if v % 2 = 0 then 2 * low (v/2) else 1
termination_by v
decreasing_by omega

theorem low_odd (h : v % 2 = 1) : low v = 1 := by
  rw [low, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem low_twice (v : Nat) : low (2*v) = 2*low v := by
  by_cases h : v = 0
  · rw [h, Nat.mul_zero, low, ite_eq_left rfl, Nat.mul_zero]
  rw [low, ite_eq_right (by omega), ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by decide)]

theorem low_pos (h : v > 0) : 0 < low v := by
  rw [low, ite_eq_right (by omega)]
  split
  · have := low_pos (v := v/2) (by omega)
    omega
  · decide
termination_by v
decreasing_by omega

/-- Value after a zero. The exception covers the signed argument −2. -/
def bump (v : Nat) := if v = 1 then 22 else if v = 2 then 11 else v + 12 * low (v-3) - 3
def next (v : Nat) (q : Bool) := if q then v+3 else bump v

theorem even_bump (h : v % 2 = 0) (h2 : 2 ≤ v) : bump v = v+9 := by
  by_cases hv : v = 2
  · subst v; decide +kernel
  rw [bump, ite_eq_right (by omega), ite_eq_right (by omega), low_odd (by omega)]
  omega

theorem odd_bump (v : Nat) (hv : v ≥ 2) :
    bump (2*v-3) = 2*bump v := by
  by_cases h2 : v = 2
  · subst v; decide +kernel
  simp only [bump, ite_eq_right (show 2*v-3 ≠ 1 by omega), ite_eq_right (show v ≠ 1 by omega),
    ite_eq_right (show v ≠ 2 by omega), ite_eq_right (show 2*v-3 ≠ 2 by omega)]
  rw [show 2*v-3-3 = 2*(v-3) by omega, low_twice]
  omega

theorem next_big (v : Nat) (h : 0 < v) (h' : v ≠ 3) (q : Bool) :
    4 ≤ next v q := by
  cases q
  · change 4 ≤ bump v
    by_cases h2 : v ≤ 2
    · rcases show v = 1 ∨ v = 2 by omega with rfl|rfl <;> decide +kernel
    have := low_pos (v := v-3) (by omega)
    rw [bump, ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  · change 4 ≤ v+3
    omega

def read (v : Nat) (w : List Bool) := w.foldl next v

@[simp] theorem read_nil (a : Nat) : read a [] = a := rfl
@[simp] theorem read_one (a : Nat) (q w) : read a (q::w) = read (next a q) w := rfl
@[simp] theorem read_cat (a : Nat) (u v : List Bool) :
    read a (u ++ v) = read (read a u) v := by simp [read]

theorem read_big (w : List Bool) (a : Nat) (h : 4 ≤ a) : 4 ≤ read a w := by
  induction w generalizing a with
  | nil => exact h
  | cons q w ih => exact ih _ (next_big _ (by omega) (by omega) _)

def enter (p : Bool) : Nat := 2-p.toNat
def value (p : Bool) := read (enter p)
theorem nonempty (h : w ≠ []) (p : Bool) : 4 ≤ value p w := by
  cases w with
  | nil => contradiction
  | cons q w =>
    exact read_big w _ (next_big (enter p) (by cases p <;> decide)
      (by cases p <;> decide) q)

def emit (p q : Bool) := List.replicate (2-q.toNat-p.toNat) (!p)
def child : Bool → List Bool → List Bool
  | _, [] => []
  | p, q::w => emit p q ++ child (!p) w

theorem balance (w : List Bool) (a b : Nat) (p : Bool) (h : a+3*p.toNat = 2*b)
    (ha : 0 < a) (na : a ≠ 3) :
    read a w + 3*(p ^^ decide (w.length%2 = 1)).toNat = 2 * read b (child p w) := by
  induction w generalizing a b p with
  | nil => simpa [child]
  | cons q w ih =>
    rw [child,read_cat,read_one,List.length_cons,
      show (p ^^ decide ((w.length+1)%2 = 1)) = ((!p) ^^ decide (w.length%2 = 1)) by
        by_cases hw : w.length%2 = 1
        · simp [show (w.length+1)%2 ≠ 1 by omega, hw]
        · simp [show (w.length+1)%2 = 1 by omega, hw]]
    have hn := next_big _ ha na q
    apply ih _ _ _ _ (by omega) (by omega)
    cases p <;> cases q
    · change a+3*0 = _ at h
      change bump a + 3*1 = 2*(b+3+3)
      rw [even_bump (by omega) (by omega)]
      omega
    · change a+3*0 = _ at h
      change a+3+3*1 = 2*(b+3)
      omega
    · change a+3*1 = _ at h
      change bump a + 3*0 = 2 * bump b
      rw [show a = 2*b-3 by omega, odd_bump b (by omega), Nat.add_zero]
    · exact h

theorem recursion (w : List Bool) (p : Bool) :
    value p w + 3*(p ^^ decide (w.length%2 = 1)).toNat = 2 * value (!p) (child p w) :=
  balance _ _ _ _ (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide)

def target (k : Nat) (p : Bool) := 2^k+1+p.toNat

theorem turn {w : List Bool} {k : Nat} {p : Bool} (h : value p w = target (k+1) p) :
    w.length % 2 = 1 ∧ value (!p) (child p w) = target k (!p) := by
  have he := recursion w p
  rw [h, target, Nat.pow_succ] at he
  by_cases hp : w.length % 2 = 1
  · refine ⟨hp,?_⟩
    cases p <;> simp [hp,target] at he ⊢ <;> omega
  · cases p <;> simp [hp] at he <;> omega

theorem finish {w : List Bool} (h : value false w = target 0 false) : w = [] := by
  by_cases he : w = []
  · exact he
  have hn := nonempty he false
  rw [h] at hn
  contradiction

theorem last {w : List Bool} (h : value true w = target 1 true) : w = [true] := by
  obtain ⟨ho,hc⟩ := turn h
  have he := finish hc
  cases w with
  | nil => contradiction
  | cons q w =>
    cases q
    · simp [child,emit] at he
    cases w with
    | nil => rfl
    | cons r w => cases r <;> simp [child, emit] at he

/-- A prefix before the output can be tracked independently. -/
theorem child_prefix {w u : List Bool} (h : u <+: w) (p : Bool) :
    child p u <+: child p w := by
  obtain ⟨x,rfl⟩ := h
  induction u generalizing p with
  | nil => exact ⟨_, rfl⟩
  | cons q u ih =>
    obtain ⟨y,hy⟩ := ih (!p)
    exact ⟨y, by simp [child, ← hy]⟩

theorem falls {k : Nat} {u : List Bool} {p : Bool} (h : value p u < 3+2^(k+1)) :
    value (!p) (child p u) < 3+2^k := by
  have he := recursion u p
  have ht : (p ^^ decide (u.length%2 = 1)).toNat ≤ 1 := Bool.toNat_le _
  rw [Nat.pow_succ] at h
  omega

theorem gone {u : List Bool} {p : Bool} (h : value p u < 3+2^0) : u = [] := by
  by_cases he : u = []
  · exact he
  have hn := nonempty he p
  omega

end Tag7.Meter
