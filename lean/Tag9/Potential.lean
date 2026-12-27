module

public import Tag9.Signal

@[expose] public section

namespace Tag9

-- Partial sums in one slot. Outside its finite row the bits alternate.
def level (xs : List Tick) (c : Nat) : Int :=
  total one (xs.take c) + if xs.length ≤ c then (c%2 : Nat) else 0

def correction (xs : List Tick) (c : Nat) := total both (xs.take c)

theorem totals_add (f : Tick → Int) (xs : List Tick) (c : Nat) (lt : c < xs.length) :
    total f (xs.take (c+1)) = total f (xs.take c) + f (paddedTick xs c) := by
  rw [List.take_succ_eq_append_getElem lt,total,total,List.map_append]
  simp only [paddedTick,List.getElem?_eq_getElem lt,Option.getD_some,List.map_cons,List.map_nil]
  generalize (List.map f (List.take c xs)) = l
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,Int.add_assoc]

theorem level_past {xs : List Tick} (h : Balanced xs) {c : Nat} (hc : xs.length ≤ c) :
    level xs c = (c%2 : Nat) ∧ correction xs c = 0 := by
  simp [level,correction,hc,List.take_of_length_le hc,h.total_zero]

theorem level_next {xs : List Tick} (h : Balanced xs) (ev : xs.length%2=0) (c : Nat) :
    level xs (c+1) = level xs c + one (paddedTick xs c) ∧
    correction xs (c+1) = correction xs c + both (paddedTick xs c) := by
  by_cases lt : c < xs.length
  · have hz : (if xs.length ≤ c+1 then ((c+1)%2:Nat) else 0) = 0 := by
      split <;> omega
    simp [level,correction,totals_add _ _ _ lt,hz,show ¬xs.length ≤ c by omega]
  · have hc : xs.length ≤ c := by omega
    rw [(level_past h hc).1,(level_past h hc).2,
      (level_past h (by omega : xs.length ≤ c+1)).1,(level_past h (by omega : xs.length ≤ c+1)).2]
    simp [paddedTick,List.getElem?_eq_none hc,alternatingTick,one,both,drift]
    split <;> simp_all <;> omega

namespace Program
variable {α : Type} [DecidableEq α] (P : Program α)

-- The beta ramp rises by two on the even columns after the panel,
-- stays at eight and descends by two on odd columns at the end.
def boost (s c : Nat) : Int :=
  if s=0 then
    if c < P.M then 0 else if c < P.M+8 then ((c-P.M+c%2 : Nat) : Int) else 8
  else if s+1=P.W ∧ P.D-8 ≤ c then ((P.D-c+c%2 : Nat) : Int) else 8

def altitude (s c : Nat) := correction (P.row s) c + P.boost s c

theorem boost_next (s c : Nat) (hc : c < P.D) :
    both (paddedTick (P.row s) c) + P.boost s (c+1) = P.boost s c + both (P.tick s c) := by
  have hm := P.panel_size.2
  have hd := P.Deven
  have hw := P.Wpos
  have fit := P.fits
  by_cases small : c < P.M
  · rw [P.tick_panel small]
    have he : P.boost s (c+1) = P.boost s c := by
      unfold boost; repeat' first | omega | split
    rw [he,Int.add_comm]
  have hl : (P.row s).length ≤ c := Nat.le_trans (P.row_info s).2.1 (by omega)
  have hp : paddedTick (P.row s) c = alternatingTick c := by
    simp [paddedTick,List.getElem?_eq_none hl]
  by_cases zero : s=0
  · have : s+1 ≠ P.W := by omega
    by_cases up : c < P.M+8
    · rw [zero] at hp
      by_cases even : c%2=1 <;>
        simp [tick,boost,zero,up,show P.M ≤ c by omega,show ¬c+1<P.M by omega,hp,
          alternatingTick,both,drift,even] <;> split <;> omega
    · simp [tick,boost,up,show ¬c+1<P.M+8 by omega,show ¬c+1<P.M by omega,
        small,zero,show 1 ≠ P.W by omega,Int.add_comm]
  · by_cases down : s+1=P.W ∧ P.D-8 ≤ c
    · have hn : s+1=P.W ∧ P.D-8 ≤ c+1 := by omega
      by_cases even : c%2=1 <;>
        simp [tick,boost,zero,down,hn,hp,alternatingTick,both,drift,even] <;> omega
    · simp only [tick,boost,ite_eq_right down,zero,false_and,↓reduceIte]
      split <;> omega

theorem local_next (s c : Nat) (hc : c < P.D) :
    level (P.row s) (c+1) = level (P.row s) c + one (P.tick s c) ∧
    P.altitude s (c+1) = P.altitude s c + both (P.tick s c) := by
  obtain ⟨h,_,ev⟩ := P.row_info s
  obtain ⟨a,b⟩ := level_next h ev c
  have eq : one (P.tick s c) = one (paddedTick (P.row s) c) := by
    simp only [tick]; split <;> first | rfl | split <;> rfl
  unfold altitude
  rw [eq,a,b]
  have := P.boost_next s c hc
  omega

theorem slot_end (s : Nat) :
    level (P.row s) P.D = 0 ∧ P.altitude s P.D = (if s+1=P.W then 0 else 8) := by
  have h := P.row_info s
  have := P.fits
  have := P.Wpos
  have := P.Deven
  obtain ⟨a,b⟩ := level_past h.1 (by omega : (P.row s).length ≤ P.D)
  rw [altitude,b,a]
  unfold boost; repeat' first | omega | split

theorem slot_start (s : Nat) :
    level (P.row s) 0 = 0 ∧ P.altitude s 0 = (if s=0 then 0 else 8) := by
  have := P.fits
  have := P.panel_size
  simp [level,altitude,correction,total,boost]
  repeat' first | omega | split

end Program
end Tag9
