module

public import Tag9.Pair
public import Tag9.Report
public import Tag9.Base

@[expose] public section

namespace Tag9
open Nine Nine.Letter

structure Bank (α : Type) where
  keys : Enum α
  flag : α
  out : α
  rest : List α
  order : keys.items = flag :: out :: rest
  size : 2 ≤ rest.length
  even : rest.length % 2 = 0

structure Board (α : Type) extends Bank α where
  g : Mask
  gap : α → Nat
  len : Nat
  small : ∀ j, gap j < len
  first : ∀ j, 1 < gap j
  sorted : keys.items.Pairwise (fun i j => gap i < gap j)
  odd : ∀ j, gap j % 2 = 1
  width : len % 2 = 0
  last : ∀ t p, lane g t p len = p

variable {α : Type} {B : Board α} {t : Int} {i : Nat} {w : Word}
    {xs : List α} {x : File α}

def Board.regs (B : Board α) (x : File α) (xs : List α) :=
  xs.map (fun j => (B.gap j,x j))

def Board.Fits (B : Board α) (t : Int) (x : File α) (w : Word) :=
  Layout B.g t B.len 0 (B.regs x B.keys.items) w

def clean (w : Word) := w.any banned = false

theorem clean_cat {w r} (h : clean w) (g : clean r) : clean (w ++ r) := by
  simp_all [clean,List.any_append]

theorem clean_off {w} (h : clean w) : d ∉ w ∧ G ∉ w ∧ b ∉ w := by
  refine ⟨?_,?_,?_⟩ <;> intro bad <;> have v : w.any banned = true := List.any_eq_true.mpr ⟨_,bad,rfl⟩
    <;> exact Bool.noConfusion ((show w.any banned = false from h).symm.trans v)
theorem Chain.clean {g j} (h : Chain g t i j w) : Tag9.clean w := by
  induction h with
  | nil => rfl
  | cons b1 hp _ ih => exact clean_cat (by clear hp; unfold Tag9.clean; revert b1; decide) ih

theorem tiles_clean (n : Nat) : clean (tiles n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact clean_cat (w:=W) rfl ih

theorem Layout.clean {g j rs} (h : Layout g t j i rs w) : Tag9.clean w := by
  induction h with
  | done c => exact c.clean
  | more c _ ih => exact clean_cat c.clean (clean_cat (tiles_clean _) ih)

theorem Chain.front {g j} (h : Chain g t i j w) (lt : i+1 < j) (r : Word) : Front (w++r) := by
  cases h with
  | nil => omega
  | cons b1 _ tail =>
    cases tail with
    | nil => omega
    | @cons _ _ a2 b2 _ _ => exact ⟨b1,b2,a2 ++ r,by simp [List.append_assoc]⟩

theorem Chain.sep {g j} (h : Chain g t i j w) (lt : i < j) (u : Bool) (n : Nat) (r : Word) :
    scan n (cut u (w++r)) = (if n=0 then [] else [n]) ++ scan 0 r := by
  induction h generalizing n u with
  | nil => omega
  | @cons i j w h hp tail ih =>
    rw [List.append_assoc]
    have hd : scan n (cut u (cell h.val ++ (w++r))) =
        (if n=0 then [] else [n]) ++ scan 0 (w++r) := by
      clear hp; revert h; cases u <;> intro h
      all_goals obtain ⟨_|_|_|v,hv⟩ := h <;> first | rfl | omega
    rw [hd]
    by_cases eq : i+1=j
    · subst j; cases tail with
      | nil => rfl
      | cons _ _ hc =>
        have mono : ∀ {g t i j w}, Chain g t i j w → i ≤ j := by
          intro g t i j w h; induction h <;> omega
        have := mono hc; omega
    · exact congrArg (_ ++ ·) (ih (by omega) false 0)

theorem Board.Fits.front (h : B.Fits t x w) : Front w := by
  unfold Fits at h
  rw [B.order] at h
  cases h with
  | more ch _ => exact ch.front (B.first _) _

def counts (x : File α) (xs : List α) := xs.map (fun j => 5*2^(x j))

theorem groups (h : Layout B.g t B.len i (B.regs x xs) w)
    (lt : i < B.len) (lt' : ∀ j ∈ xs, i < B.gap j)
    (ord : xs.Pairwise (fun j k => B.gap j < B.gap k)) (n : Nat) (u : Bool) :
    scan n (cut u w) = (if n = 0 then [] else [n]) ++ counts x xs := by
  induction xs generalizing i w n u with
  | nil =>
    cases h with
    | done ch => simpa [counts,scan] using ch.sep lt u n []
  | cons j js ih =>
    cases h with
    | @more _ _ _ c v _ ch tail =>
      rw [ch.sep (lt' j (by simp)),block,scan_tiles]
      rw [List.pairwise_cons] at ord
      have hx := ih tail (B.small j) ord.1 ord.2 (0+5*2^(x j)) false
      simp only [cut,Bool.false_eq_true,↓reduceIte] at hx
      have := Nat.two_pow_pos (x j)
      rw [hx]; simp [counts,show 5*2^(x j) ≠ 0 by omega]

theorem Board.Fits.readout (h : B.Fits t x w) (u : Bool) :
    decode (cut u w) = readValue (5*2^(x B.flag)) (5*2^(x B.out)) (counts x B.rest) := by
  have front := h.front
  unfold Fits at h
  have cl := h.clean
  have lt : 0 < B.len := Nat.lt_of_le_of_lt (Nat.zero_le _) (B.small B.flag)
  have sc := groups h lt (fun j _ => Nat.lt_trans (by decide) (B.first j)) B.sorted 0 u
  rw [B.order] at sc
  have hd : (cut u w).head? = some A := by
    obtain ⟨_,_,_,rfl⟩ := front
    cases u <;> rfl
  have ok : (cut u w).any banned = false := by
    cases u with
    | false => exact cl
    | true => cases w <;> simp_all [clean,cut]
  unfold decode
  rw [ite_eq_left ⟨hd,ok⟩,sc]
  rfl

def Safe (x : File α) := ∃ j, ∀ i, i ≠ j → 2 ≤ x i

theorem Board.Fits.silent (h : B.Fits t x w) (safe : Safe x) (u : Bool) :
    quietWord (cut u w) := by
  have hn := B.keys.unique
  rw [B.order] at hn
  obtain ⟨j,hj⟩ := safe
  have found : ∃ i ∈ B.rest, i ≠ j := by
    have sz := B.size
    generalize B.rest = l at hn sz ⊢
    obtain _ | ⟨r, _ | ⟨s,rs⟩⟩ := l
    · simp at sz
    · simp at sz
    · simp only [List.nodup_cons,List.mem_cons,not_or] at hn
      by_cases eq : r=j
      · exact ⟨s,by simp,by subst j; exact Ne.symm hn.2.2.1.1⟩
      · exact ⟨r,by simp,eq⟩
  obtain ⟨i,hi,hne⟩ := found
  have bound : 4 ≤ 2^(x i) := Nat.pow_le_pow_right (by decide : 0 < 2) (hj i hne)
  unfold quietWord
  rw [h.readout]
  simp only [readValue]
  split
  · next hy =>
    have bad := List.all_eq_true.mp hy.2.2.2.1 _ (List.mem_map_of_mem (f:=fun j => 5*2^(x j)) hi)
    simp only [beq_iff_eq] at bad
    omega
  · rfl
end Tag9
