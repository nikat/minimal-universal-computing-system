module

public import Tag9.Position

@[expose] public section

namespace Tag9

def alternatingTick (c : Nat) : Tick :=
  let down := decide (c%2 = 1)
  (down,!down)

def paddedTick (row : List Tick) (c : Nat) := row[c]?.getD (alternatingTick c)

namespace Program
variable {α : Type} [DecidableEq α] (P : Program α)

-- The control row is at zero. Row i starts at pair time T - distance i.
def row (s : Nat) : List Tick :=
  if s = 0 then P.bank.panel P.code none
  else match P.bank.keys.items.find? (fun i => s == P.W - P.offset i) with
    | some i => P.bank.panel P.code (some i)
    | none => []

theorem row_info (s : Nat) : Balanced (P.row s) ∧
    (P.row s).length ≤ P.M ∧ (P.row s).length%2 = 0 := by
  have normal (o) : Balanced (P.bank.panel P.code o) ∧
      (P.bank.panel P.code o).length ≤ P.M ∧ (P.bank.panel P.code o).length%2=0 := by
    rw [P.bank.panel_length]
    exact ⟨P.bank.panel_balanced _ _,Nat.le_refl _,P.panel_size.2⟩
  unfold row
  split
  · exact normal _
  · split
    · exact normal _
    · exact ⟨rfl,Nat.zero_le _,rfl⟩

theorem row_at (i : α) : P.row (P.W-P.offset i) = P.bank.panel P.code (some i) := by
  have hi := P.offset_lt i
  rw [row,ite_eq_right (by omega)]
  split
  · next j h =>
    have h1 := List.find?_some h
    simp only [beq_iff_eq] at h1
    have := P.offset_lt j
    rw [P.offset_inj (show P.offset j = P.offset i by omega)]
  · next h =>
    have h1 := List.find?_eq_none.mp h i (P.bank.keys.complete i)
    simp at h1

-- The eight pairs after the panel and the last eight pairs change only beta.
def tick (s c : Nat) : Tick :=
  let r := paddedTick (P.row s) c
  if s = 0 ∧ P.M ≤ c ∧ c < P.M+8 then (r.1,false)
  else if s+1=P.W ∧ P.D-8 ≤ c then (r.1,true)
  else r

def pairAt (t : Int) := P.tick (P.slot t) (P.col t)

def stream (t : Int) : Bool :=
  if t%2=0 then (P.pairAt (t/2)).1 else (P.pairAt (t/2)).2

theorem pair_period (t : Int) : P.pairAt (t+P.T) = P.pairAt t := by
  simp only [pairAt,(P.period t).1,(P.period t).2]

theorem stream_period (t : Int) : P.stream (t+P.len) = P.stream t := by
  have l : (P.len:Int) = 2*(P.T:Int) := by simp [len]
  unfold stream
  rw [l,show (t+2*(P.T:Int))%2=t%2 by omega,show (t+2*(P.T:Int))/2=t/2+P.T by omega,
    P.pair_period]

theorem stream_even (t : Int) : P.stream (2*t) = (P.pairAt t).1 := by
  unfold stream
  rw [ite_eq_left (by omega),show 2*t/2=t by omega]

theorem stream_odd (t : Int) : P.stream (2*t+1) = (P.pairAt t).2 := by
  unfold stream
  rw [ite_eq_right (by omega),show (2*t+1)/2=t by omega]

theorem tick_panel {s c : Nat} (hc : c < P.M) :
    P.tick s c = paddedTick (P.row s) c := by
  have := P.fits
  unfold tick
  simp only [show ¬P.M ≤ c by omega,show ¬P.D-8 ≤ c by omega,and_false,false_and,↓reduceIte]

theorem control_at {c : Nat} (hc : c < P.M) :
    (P.bank.panel P.code none)[c]? = some (P.pairAt c) := by
  have hd : c < P.D := by have := P.fits; omega
  rw [pairAt,P.col_small hd,P.slot_small hd,P.tick_panel hc]
  have hl : c < (P.bank.panel P.code none).length := by rw [P.bank.panel_length]; exact hc
  simp [paddedTick,row,List.getElem?_eq_getElem hl]

theorem signal_at {c : Nat} (hc : c < P.M) (i : α) :
    (P.bank.panel P.code (some i))[c]? = some (P.pairAt (c-P.distance i)) := by
  have hd : c < P.D := by have := P.fits; omega
  rw [pairAt,P.col_back,P.col_small hd,P.slot_back hd,P.tick_panel hc,P.row_at]
  have hl : c < (P.bank.panel P.code (some i)).length := by rw [P.bank.panel_length]; exact hc
  simp [paddedTick,List.getElem?_eq_getElem hl]

end Program
end Tag9
