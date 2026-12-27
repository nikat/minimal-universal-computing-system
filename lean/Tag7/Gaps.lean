module
public import Tag7.Stop

@[expose] public section
namespace Tag7

def stride (i : Nat) := 8^i
def width (i : Nat) := 1024*stride i
def mark (i : Nat) := 768*stride i
def gap (i : Nat) := 4*mark i-1

theorem stride_pos (i) : 0 < stride i := Nat.pow_pos (by decide)
theorem stride_succ (i) : stride (i+1) = 8*stride i := Nat.pow_succ'
theorem stride_mono {i j} (h : i≤j) : stride i ≤ stride j :=
  Nat.pow_le_pow_right (by decide) h
theorem stride_sep {i j} (h : i<j) : 8*stride i ≤ stride j := by
  rw [← stride_succ]; exact stride_mono h

theorem width_dyad (i) : Dyad (width i) := by
  refine ⟨10+3*i,?_⟩
  rw [Nat.pow_add,Nat.pow_mul];rfl

theorem gap_eq (i) : gap i + 1 = 3*width i := by
  have := stride_pos i
  unfold gap mark width
  omega

theorem gap_mark (i) : gap i + 1 = 4*mark i := by
  have := stride_pos i
  unfold gap mark;omega
theorem gap_pos (i) : 0 < gap i := by
  have := stride_pos i
  unfold gap mark;omega

theorem gap_odd (i) : odd (gap i) = true := by
  have := gap_mark i; unfold odd;rw [decide_eq_true (by omega)]

theorem gap_sign (i) : sign (gap i) = false := by
  have := gap_mark i; unfold sign;rw [decide_eq_false (by omega)]

theorem gap_lt {i j} (h : i<j) : gap i < gap j := by
  have := stride_sep h; have := stride_pos i
  unfold gap mark;omega

theorem gap_le {i j} (h : i≤j) : gap i ≤ gap j := by
  have := stride_mono h
  unfold gap mark;omega

/-- One parity change at each erased main block, starting with row 2. -/
def crossings (s : Nat) : Nat → Bits
  | 0 => fun _ => false
  | n+1 => fun v => if v < mark s then false else !(crossings (s+1) n v)

def flags (N : Nat) := crossings 2 (N-2)

theorem cross_far {i s n : Nat} (hi : gap (s+n) < i) :
    crossings s n (i/4) = odd n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hl := gap_le (Nat.le_add_right s (n+1))
    have := gap_mark s
    rw [crossings];dsimp only;rw [ite_eq_right (by omega),ih (by rw [show s+1+n=s+(n+1) by omega];exact hi)]
    unfold odd
    by_cases he : n%2=1
    · simp [he,show (n+1)%2≠1 by omega]
    · simp [he,show (n+1)%2=1 by omega]

theorem flags_off (hN : N%2=0) (sz : 4 ≤ N) (fit : gap N < B)
    (i : Nat) (hi : B ≤ 4*i) : flags N i = false := by
  have h := cross_far (i:=4*i) (s:=2) (n:=N-2) (by rw [show 2+(N-2)=N by omega];omega)
  rw [Nat.mul_div_cancel_left _ (by decide)] at h
  rw [flags,h,odd,decide_eq_false (by omega)]

theorem crosses {s n j t : Nat} (hj : s ≤ j) (endAt : j < s+n)
    (lo : gap j < t) (hi : t ≤ gap (j+1)) :
    crossings s n (t/4) = odd (j+1-s) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    have := gap_mark s
    have := gap_le hj
    rw [crossings];dsimp only;rw [ite_eq_right (by omega)]
    by_cases e : s=j
    · subst s
      have := gap_mark (j+1)
      rw [show j+1-j=1 by omega]
      cases n with
      | zero => rfl
      | succ n => rw [crossings];dsimp only;rw [ite_eq_left (by omega)];rfl
    rw [ih (by omega) (by omega)]
    unfold odd
    by_cases he : (j+1-s)%2=1
    · simp [he,show (j-s)%2≠1 by omega]
    · simp [he,show (j-s)%2=1 by omega]

theorem flags_before {t} (N) (ht : t ≤ gap 2) : flags N (t/4) = false := by
  have := gap_mark 2
  unfold flags
  cases N-2 with
  | zero => rfl
  | succ n => rw [crossings];dsimp only;rw [ite_eq_left (by omega)]

theorem flags_band {N j t : Nat} (hj : 2 ≤ j) (hj' : j<N)
    (lo : gap j < t) (hi : j+1<N → t ≤ gap (j+1)) :
    flags N (t/4) = !odd j := by
  have h : crossings 2 (N-2) (t/4) = odd (j+1-2) := by
    by_cases he : j+1=N
    · have aux (s n : Nat) (h1 : s+n=j+1) :
          crossings s n (t/4) = odd n := by
        induction n generalizing s with
        | zero => rfl
        | succ n ih =>
          have := gap_le (i:=s) (j:=j) (by omega)
          have := gap_mark s
          rw [crossings];dsimp only;rw [ite_eq_right (by omega),ih (s+1) (by omega)]
          unfold odd
          by_cases hz : n%2=1
          · simp [hz,show (n+1)%2≠1 by omega]
          · simp [hz,show (n+1)%2=1 by omega]
      rw [he]
      exact aux _ _ (by omega)
    exact crosses hj (by omega) lo (hi (by omega))
  rw [flags,h]
  unfold odd
  by_cases hz : j%2=1
  · simp [hz,show (j-1)%2≠1 by omega]
  · simp [hz,show (j-1)%2=1 by omega]

end Tag7
