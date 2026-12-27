module

public import Tag9.Panel

@[expose] public section

namespace Tag9

structure Program (α : Type) where
  bank : Bank α
  code : Code α

variable {α : Type} [DecidableEq α]

theorem sorted (l : List α) (h : l.Nodup) :
    l.Pairwise (fun x y => pos x l < pos y l) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.pairwise_cons]
    have ne (i) (hi : i ∈ l) : i ≠ a := by intro he;subst i;exact h.1 hi
    exact ⟨fun i hi => by simp [pos_cons,ne i hi],
      List.Pairwise.imp_of_mem (fun {i j} hi hj e => by simpa [pos_cons,ne i hi,ne j hj] using e) (ih h.2)⟩

theorem pow_lt {i j : Nat} (h : i < j) : 2^i < 2^j := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j from h)
  rw [Nat.pow_succ] at a
  have := Nat.two_pow_pos i
  omega

namespace Program
variable (P : Program α)

def M := P.bank.sizePanel P.code
def k := (P.M + 8 - 1).log2 + 1
def D := 2^P.k
def n := P.bank.keys.items.length
def W := 2^P.n
def T := P.W * P.D
def offset (i : α) := 2^(pos i P.bank.keys.items)
def distance (i : α) := P.offset i * P.D
def gap (i : α) := 2*P.distance i - 1
def len := 2 * P.T

theorem panel_size : 22 ≤ P.M ∧ P.M % 2 = 0 := P.bank.panel_size _
theorem fits : P.M+8 ≤ P.D := by
  have h := Nat.lt_log2_self (n:=P.M+8-1)
  unfold D k; omega

theorem Dpos : 0 < P.D := Nat.two_pow_pos _
theorem Deven : P.D % 2 = 0 := by simp [D,k,Nat.pow_succ]
omit [DecidableEq α] in
theorem Wpos : 1 < P.W := by
  change 2^0 < 2^P.n
  apply pow_lt
  simp [n,P.bank.order]

theorem room : P.M < P.T :=
  Nat.lt_of_lt_of_le (by have := P.fits; omega : P.M < P.D)
    (Nat.le_mul_of_pos_left _ (Nat.lt_trans (by decide) P.Wpos))

theorem offset_pos (i : α) : 0 < P.offset i := Nat.two_pow_pos _
theorem offset_lt (i : α) : P.offset i < P.W :=
  pow_lt (pos_lt (P.bank.keys.complete i))

theorem offset_inj {i j : α} (e : P.offset i = P.offset j) : i = j := by
  apply pos_inj (P.bank.keys.complete i) (P.bank.keys.complete j)
  unfold offset at e
  rcases Nat.lt_trichotomy (pos i P.bank.keys.items) (pos j P.bank.keys.items) with h|h|h
  · have := pow_lt h; omega
  · exact h
  · have := pow_lt h; omega

theorem distance_pow (i : α) : P.distance i = 2^(pos i P.bank.keys.items+P.k) := by
  rw [Nat.pow_add]; rfl

theorem len_pow : P.len = 2^(P.n + P.k + 1) := by
  rw [Nat.pow_succ,Nat.pow_add,Nat.mul_comm]; rfl

theorem distance_pos (i : α) : 2 ≤ P.distance i :=
  Nat.le_trans (by have := P.fits; omega : 2 ≤ P.D) (Nat.le_mul_of_pos_left _ (P.offset_pos i))

theorem first (i : α) : 1 < P.gap i := by have := P.distance_pos i; unfold gap; omega
theorem odd (i : α) : P.gap i % 2 = 1 := by have := P.distance_pos i; unfold gap; omega

theorem small (i : α) : P.gap i < P.len := by
  have := Nat.mul_lt_mul_of_pos_right (P.offset_lt i) P.Dpos
  unfold gap distance len T; omega

theorem ordered : P.bank.keys.items.Pairwise (fun i j => P.gap i < P.gap j) := by
  apply List.Pairwise.imp _ (sorted _ P.bank.keys.unique)
  intro i j h
  have h1 : P.offset i < P.offset j := pow_lt h
  have := Nat.mul_lt_mul_of_pos_right h1 P.Dpos
  unfold gap distance; omega

-- Pair times, including the negative times used to seed the clock, are
-- represented in a rectangular array of W slots of width D.
def col (t : Int) := (t % (P.D:Int)).toNat
def slot (t : Int) := ((t / (P.D:Int)) % (P.W:Int)).toNat

theorem col_lt (t : Int) : P.col t < P.D := by
  have := P.Dpos
  have h := Int.emod_lt_of_pos t (by omega : 0 < (P.D:Int))
  unfold col; omega

theorem slot_lt (t : Int) : P.slot t < P.W := by
  have := P.Wpos
  have h := Int.emod_lt_of_pos (t/P.D) (by omega : 0 < (P.W:Int))
  unfold slot; omega

theorem col_shift (t u : Int) : P.col (t + u*P.D) = P.col t := by
  unfold col
  rw [Int.add_emod,Int.mul_emod_left,Int.add_zero,Int.emod_emod]

theorem slot_shift (t u : Int) :
    P.slot (t + u*P.D) = ((t/(P.D:Int)+u) % P.W).toNat := by
  have := P.Dpos
  rw [slot,Int.add_mul_ediv_right _ _ (by omega)]

theorem col_small {t : Nat} (h : t < P.D) : P.col t = t := by
  simp only [col,Int.emod_eq_of_lt (by omega : 0 ≤ (t:Int)) (by omega : (t:Int) < P.D)]
  simp

theorem slot_small {t : Nat} (h : t < P.D) : P.slot t = 0 := by
  simp [slot,Int.ediv_eq_zero_of_lt (by omega : 0 ≤ (t:Int)) (by omega : (t:Int) < P.D)]

theorem col_back (t : Int) (i : α) : P.col (t-P.distance i) = P.col t := by
  rw [distance,Int.natCast_mul,Int.sub_eq_add_neg,← Int.neg_mul,P.col_shift]

theorem slot_back {t : Nat} (h : t < P.D) (i : α) :
    P.slot (t-P.distance i) = P.W-P.offset i := by
  rw [distance,Int.natCast_mul,Int.sub_eq_add_neg,← Int.neg_mul,P.slot_shift,
    Int.ediv_eq_zero_of_lt (by omega : 0 ≤ (t:Int)) (by omega : (t:Int) < P.D),Int.zero_add]
  have := P.offset_lt i; have := P.offset_pos i
  have he : (-(P.offset i:Int)) % P.W = (P.W:Int) - P.offset i := by
    rw [← Int.emod_eq_of_lt (by omega : 0 ≤ (P.W:Int) - P.offset i)
      (by omega : (P.W:Int) - P.offset i < P.W)]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show -(P.offset i:Int) - (P.W-P.offset i) = -(P.W:Int) by omega]
    simp
  rw [he]; omega

theorem period (t : Int) : P.slot (t+P.T) = P.slot t ∧ P.col (t+P.T) = P.col t := by
  rw [T,Int.natCast_mul,P.slot_shift,P.col_shift]
  simp [slot]
end Program
end Tag9
