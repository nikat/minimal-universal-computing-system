module

public import Tag8.Physical

@[expose] public section

namespace Tag8
open Eight Eight.Letter

/-- A bit at each gap. Two adjacent bits determine the intervening padding. -/
abbrev Line := Nat → Bool

def strip (m : Line) (i : Nat) : Nat → Word
  | 0 => []
  | n+1 => cell (bit (m i ^^ m (i+1))) ++ strip m (i+1) n

def band (m : Line) (i j : Nat) := strip m i (j-i)

theorem strip_end (m i n) : Ends (strip m i (n+1)) := by
  induction n generalizing i with
  | zero => exact ⟨[],_,by rw [strip,strip,List.append_nil];rfl⟩
  | succ n ih =>
    obtain ⟨r,x,h⟩ := ih (i+1)
    rw [strip,h,← List.append_assoc]
    exact ⟨_,_,rfl⟩

theorem band_end {i j} (m) (h : i < j) : Ends (band m i j) := by
  unfold band
  rw [show j-i = j-i-1+1 by omega]
  exact strip_end ..

theorem Ends.prepend {v} (h : Ends v) (w : Word) : Ends (w ++ v) := by
  obtain ⟨r,x,rfl⟩ := h
  exact ⟨w ++ r,x,by simp [List.append_assoc]⟩

def clear (w : Word) := w.any banned = false

theorem clear.clean {w} (h : clear w) : Clean w := by
  have no := List.any_eq_false.mp h
  exact ⟨fun hd => no d hd rfl,fun hg => no G hg rfl⟩

theorem clear.cat {w r} (h : clear w) (g : clear r) : clear (w ++ r) := by
  simp_all [clear,List.any_append]

theorem strip_clear (m i n) : clear (strip m i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [strip]
    apply clear.cat _ (ih _)
    cases m i ^^ m (i+1) <;> rfl

theorem block_clear (n : Nat) : clear (block n) := by
  unfold block
  generalize 2^n = u
  induction u with
  | zero => rfl
  | succ u ih => exact clear.cat (w:=W) rfl ih

-- A whole band sees one fixed third lane until the next data insertion.
def Flow (l m : Line) (i j : Nat) (v : Bool) :=
  ∀ a, i ≤ a → a < j → (m a ^^ m (a+1)) = (l a ^^ v)

theorem band_live {l m : Line} {i j : Nat} {p v : Bool} (le : i ≤ j)
    (live : kill p (p ^^ v) = false) (flow : Flow l m i j v) :
    Triple (p ^^ l i) p (p ^^ v) (band l i j) (p ^^ l j) p (p ^^ v) (band m i j) := by
  unfold band
  generalize eq : j-i = n
  induction n generalizing i with
  | zero =>
    have : i=j := by omega
    subst i
    exact ⟨by simp [strip,exitBit],by simp [strip,F,exitBit],by simp [strip,F,exitBit],
      by simp [strip,F]⟩
  | succ n ih =>
    rw [strip,strip]
    have h := ih (i:=i+1) (by omega) (fun a ha hb => flow a (by omega) hb) (by omega)
    refine Triple.cat ?_ h
    rw [flow i (by omega) (by omega)]
    generalize l i = x, l (i+1) = y
    clear flow h
    cases x <;> cases y <;> cases v <;> cases p <;> first | contradiction | exact ⟨rfl,rfl,rfl,rfl⟩

variable {ι : Type}

/-- Clock bands alternate with the data blocks at the indicated gaps. -/
def body (L : Nat) (gap : ι → Nat) (m : Line) (data : ι → Word) (i : Nat) : List ι → Word
  | [] => band m i L
  | j::js => band m i (gap j) ++ (data j ++ body L gap m data (gap j) js)

structure Ordered (L : Nat) (gap : ι → Nat) (i : Nat) (xs : List ι) : Prop where
  before : ∀ a ∈ xs, i < gap a
  below : ∀ a ∈ xs, gap a < L
  inc : xs.Pairwise (fun a b => gap a < gap b)

variable {L i : Nat} {gap : ι → Nat} {xs : List ι} {j : ι}

theorem Ordered.tail (h : Ordered L gap i (j::xs)) : Ordered L gap (gap j) xs := by
  obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp h.inc
  exact ⟨lt,fun a ha => h.below a (List.mem_cons_of_mem _ ha),sorted⟩

theorem body_end (m : Line) (f : ι → Word) (h : Ordered L gap i xs) (sm : i < L) :
    Ends (body L gap m f i xs) := by
  induction xs generalizing i with
  | nil => exact band_end _ sm
  | cons j js ih => exact ((ih h.tail (h.below _ (by simp))).prepend _).prepend _

theorem body_clear (m : Line) (f : ι → Nat) :
    clear (body L gap m (fun j => block (f j)) i xs) := by
  induction xs generalizing i with
  | nil => exact strip_clear ..
  | cons j js ih => exact (strip_clear ..).cat ((block_clear _).cat ih)

end Tag8
