module

public import Tag8.Shape
public import Tag8.Readout

@[expose] public section

namespace Tag8
open Tag9 (Code pos pos_cons pos_lt sorted)
open Eight (bit)

variable {α : Type} [DecidableEq α]

theorem pos_twins {xs : List α} {i : α} (h : i ∈ xs) (r : Bool) :
    pos (i,r) (twins xs) = 2*pos i xs + bit r := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change pos (i,r) ((a,false)::(a,true)::twins xs) = _
    rw [pos_cons,pos_cons,pos_cons]
    by_cases he : i=a
    · subst a
      cases r <;> simp [bit]
    · have h' := ih ((List.mem_cons.mp h).resolve_left he)
      simp [he,h'];omega

/-- A finite list of gates, followed by preparation and the terminal slot. -/
structure Program (α : Type) where
  bank : Bank α
  code : Code α

namespace Program
variable (P : Program α)

def tasks := P.code.map (fun g => Task.gate g false) ++ [.gate P.bank.prepare true,.close]
def count := P.tasks.length
def levels := P.bank.keys.length
def index (j : Copy α) := P.levels - (pos j P.bank.keys+1)

-- All periods are measured in 256-pair slots. Distances between a gap
-- and the last cell are twice the corresponding number of pairs.
def height := P.count.log2+1
def types := 4^P.height
def depth := P.levels+P.height
def width (r : Nat) := P.types*4^r
def stage := P.width P.levels
def slots := P.width P.depth
def span (r : Nat) := 512*P.width r
def size := 512*P.slots
def len := P.size-1
def gap (j : Copy α) := P.len-P.span (P.index j)
def radius (i : α) := 256*P.width (P.index (i,true))

theorem idx (j : Copy α) : P.index j < P.levels := by
  have h : pos j P.bank.keys < P.levels := pos_lt (P.bank.complete j)
  unfold index;omega

theorem adjacent (i : α) : P.index (i,false) = P.index (i,true)+1 := by
  have ord : i ∈ P.bank.order := P.bank.all i
  have h : pos (i,true) P.bank.keys < P.levels := pos_lt (P.bank.complete _)
  unfold index
  simp only [Bank.keys,pos_twins ord,bit,↓reduceIte,Bool.false_eq_true] at h ⊢
  omega

theorem types_gt : P.count < P.types := by
  have h := Nat.lt_log2_self (n:=P.count)
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)

theorem types_pos : 0 < P.types := Nat.pow_pos (by decide)
theorem width_pos (k : Nat) : 0 < P.width k := Nat.mul_pos P.types_pos (Nat.pow_pos (by decide))
theorem width_pow (k : Nat) : P.width k = 2^(2*(P.height+k)) := by
  rw [Nat.pow_mul,Nat.pow_add];rfl
theorem span_pow (k : Nat) : P.span k = 2^(9+2*(P.height+k)) := by
  rw [span,P.width_pow,Nat.pow_add]
theorem width_next (k : Nat) : P.width (k+1) = 4*P.width k := by
  rw [width,width,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 4]
theorem width_mono {a b : Nat} (h : a ≤ b) : P.width a ≤ P.width b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
theorem width_lt {a b : Nat} (h : a < b) : P.width a < P.width b :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) h) P.types_pos

theorem capacity : P.slots = P.types*P.stage := by
  unfold slots stage depth width
  rw [Nat.pow_add,Nat.mul_comm (4^P.levels),← Nat.mul_assoc,← Nat.mul_assoc]
  rfl

theorem depth_gt (j) : P.index j < P.depth :=
  Nat.lt_of_lt_of_le (P.idx j) (Nat.le_add_right ..)

theorem slot_room (j) : P.width (P.index j) < P.slots := P.width_lt (P.depth_gt j)

theorem room (j) : 0 < P.gap j := by
  have := P.slot_room j
  unfold gap len size span;omega

theorem below (j) : P.gap j < P.len := by
  have := P.room j
  unfold gap span at *
  have := P.width_pos (P.index j)
  omega

theorem odd (j) : P.gap j % 2 = 1 := by
  have := P.slot_room j
  unfold gap len size span;omega

theorem ordered : Ordered P.len P.gap 0 P.bank.keys := by
  refine ⟨fun j _ => P.room j,fun j _ => P.below j,?_⟩
  apply List.Pairwise.imp_of_mem _ (sorted _ P.bank.nodup)
  intro i j _ hj lt
  have h : pos j P.bank.keys < P.levels := pos_lt hj
  have less : P.index j < P.index i := by unfold index;omega
  have := P.width_lt less
  have room := P.room i
  unfold gap span at *
  omega

theorem spacing (i : α) :
    Spacing P.len (P.gap (i,false)) (P.gap (i,true)) (2*P.radius i) := by
  have x := P.room (i,false)
  have y := P.room (i,true)
  refine ⟨⟨9+2*(P.height+P.index (i,true)),?_⟩,?_,?_⟩
  · rw [← P.span_pow];unfold span radius;omega
  all_goals
    simp only [gap,span,P.adjacent,P.width_next,radius] at *
    omega

def device : Device (Copy α) where
  L := P.len
  gap := P.gap
  keys := P.bank.keys
  full := P.bank.complete
  ordered := P.ordered

end Program
end Tag8
