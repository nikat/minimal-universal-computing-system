import Tag10.Layout
import ReversibleCounter
namespace Tag10
open SixSymbol (Enum Mask File Gate Change)
set_option linter.unusedSectionVars false
open ReversibleCounter (pos pos_inj pos_lt)

-- One slot contains eight consecutive commands. At the start of a slot
-- the selected register has offset zero, and the others have offset two.
structure Plan (α : Type) where
  keys : Enum α
  mark : α
  out : α
  rest : List α
  order : keys.items = mark::out::rest
  gates : List (Option (Gate α))
  logR : Nat
  size : gates.length = 2^logR

namespace Plan
variable {α : Type} [DecidableEq α] (P : Plan α)
def D (i : α) : Nat := 4 ^ pos i P.keys.items
def width := 4 ^ P.keys.items.length
def rounds := 2 ^ P.logR
def slots := P.rounds * P.width
def power := P.logR + 2*P.keys.items.length + 3
def len := 2 ^ P.power

theorem length_eq : P.len = P.slots * 8 := by
  simp only [len,power,slots,width,rounds,Nat.pow_add,Nat.pow_mul]

theorem width_pos : 4 ≤ P.width := by
  change 4^1 ≤ 4^_
  apply Nat.pow_le_pow_right (by decide)
  rw [P.order]; simp

theorem rounds_pos : 0 < P.rounds := Nat.two_pow_pos _
theorem long : P.width ≤ P.slots := Nat.le_mul_of_pos_left _ P.rounds_pos
theorem Dpos (i) : 0 < P.D i := Nat.pow_pos (by decide)
theorem Dsmall (i) : 4*P.D i ≤ P.width := by
  have h := Nat.pow_le_pow_right (n:=4) (by decide) (show pos i P.keys.items + 1 ≤ P.keys.items.length from
    pos_lt (P.keys.complete i))
  rwa [Nat.pow_succ,Nat.mul_comm] at h

theorem gap4 {i j} (h : pos i P.keys.items < pos j P.keys.items) : 4*P.D i ≤ P.D j := by
  rw [Nat.mul_comm, D, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) h

theorem apart (i j) : i=j ∨ 4*P.D i ≤ P.D j ∨ 4*P.D j ≤ P.D i := by
  rcases Nat.lt_trichotomy (pos i P.keys.items) (pos j P.keys.items) with h|h|h
  · exact .inr (.inl (P.gap4 h))
  · exact .inl (pos_inj (P.keys.complete i) (P.keys.complete j) h)
  · exact .inr (.inr (P.gap4 h))

theorem Dinj {i j} (h : P.D i = P.D j) : i=j := by
  have := P.Dpos i
  rcases P.apart i j with e|e|e <;> first | exact e | omega

theorem first : P.D P.mark = 1 := by simp [D,P.order,pos]

def off : Option α → Nat
 | none => 0
 | some i => P.D i

theorem osmall (i) : 4*P.off i ≤ P.width := by
  cases i with
  | none => simp [off]
  | some i => exact P.Dsmall i

theorem sep (i j) : i=j ∨ 4*P.off i ≤ P.off j ∨ 4*P.off j ≤ P.off i := by
  cases i <;> cases j <;> simp [off] <;> apply apart

theorem oinj {i j} (h : P.off i = P.off j) : i=j := by
  cases i <;> cases j <;> simp [off] at * <;>
    first | apply P.Dinj h | have := P.Dpos (by assumption); omega

theorem ruler {i j k l} (ne : P.D i ≠ P.off j)
    (h : P.D i + P.off l = P.D k + P.off j) : i=k ∧ j=l := by
  have hi := P.Dpos i
  have hk := P.Dpos k
  have a := P.sep (some i) j
  have b := P.sep (some k) l
  change (some i = j ∨ 4*P.D i ≤ P.off j ∨ 4*P.off j ≤ P.D i) at a
  change (some k = l ∨ 4*P.D k ≤ P.off l ∨ 4*P.off l ≤ P.D k) at b
  rcases a with rfl|a|a
  · exact (ne rfl).elim
  all_goals
    rcases b with rfl|b|b
    · simp [off] at *; omega
    all_goals
      rcases P.apart i k with rfl|c|c
      · exact ⟨rfl,P.oinj (by omega)⟩
      all_goals rcases P.sep j l with rfl|d|d <;> omega

def loc (s : Int) := s % (P.width:Int)
def row (s : Int) := ((s / (P.width:Int)) % (P.rounds:Int)).toNat

theorem loc_eq {s x : Int} (lo : 0 ≤ x) (hi : x < P.width) :
    P.loc s = x ↔ (s-x) % (P.width:Int) = 0 := by
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_of_lt lo hi]; rfl

theorem loc_shift (s : Int) (j : α) :
    P.loc (s - P.D j) = 0 ↔ P.loc s = P.D j := by
  have := P.Dsmall j
  have := P.Dpos j
  exact (P.loc_eq (by omega) (by omega)).symm

theorem loc_small {s : Int} (h : -↑P.width < s) (l : s < P.width)
    (e : P.loc s = 0) : s=0 := by
  by_cases k : 0 ≤ s
  · rwa [loc,Int.emod_eq_of_lt k l] at e
  have eq : P.loc (s+P.width) = 0 := by simp [loc,Int.add_emod,show s % (P.width:Int) = 0 from e]
  rw [loc,Int.emod_eq_of_lt (by omega) (by omega)] at eq; omega

theorem diff_unique (z : Int) {i j k l}
    (nz : P.loc z ≠ 0)
    (a : P.loc (z+P.off j) = P.D i) (b : P.loc (z+P.off l) = P.D k) :
    i=k ∧ j=l := by
  have := P.Dpos i; have := P.Dpos k
  have := P.Dsmall i; have := P.Dsmall k
  have := P.osmall j; have := P.osmall l
  rw [P.loc_eq (by omega) (by omega)] at a b
  apply P.ruler
  · intro e
    rw [e,Int.add_sub_cancel] at a; exact nz a
  · have eq := (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (a.trans b.symm))
    have h := P.loc_small (by omega) (by omega) eq
    omega

theorem loc_period (s : Int) : P.loc (s + P.slots) = P.loc s := by
  simp only [loc,slots,Int.natCast_mul]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show s+↑P.rounds*↑P.width-s=↑P.rounds*(P.width:Int) by omega]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_left ..)

theorem row_period (s : Int) : P.row (s + P.slots) = P.row s := by
  have := P.width_pos
  simp only [row,slots,Int.natCast_mul,Int.add_mul_ediv_right _ _ (show (P.width:Int) ≠ 0 by omega)]
  simp [Int.add_emod]

theorem coords {b k : Nat} (hb : b < P.rounds) (hk : k < P.width) :
    P.loc (↑(b*P.width+k:Nat)) = k ∧ P.row (↑(b*P.width+k:Nat)) = b := by
  have := P.width_pos
  have lo : 0 ≤ (k:Int) := by omega
  have hi : (k:Int) < P.width := by omega
  constructor
  · rw [P.loc_eq lo hi,Int.natCast_add,Int.add_sub_cancel,Int.natCast_mul]
    exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_left ..)
  · rw [row,Int.natCast_add,Int.natCast_mul,Int.add_comm,Int.add_mul_ediv_right _ _ (by omega),
        Int.ediv_eq_zero_of_lt lo hi,Int.zero_add,Int.emod_eq_of_lt (by omega) (by omega)]
    simp
end Plan
end Tag10
