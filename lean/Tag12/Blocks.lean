import Tag12.Trace
import SixSymbol

namespace Tag12
open Sym
open SixSymbol (Mask differences delta adjust)

-- k never changes inside the third sweep.
structure Triple (u p k : Bool) (w : Word) (v' q : Bool) (out : Word) : Prop where
  c : exitBit u w = v'
  mid : exitBit p (F u w) = q
  last : exitBit k (F p (F u w)) = k
  result : F k (F p (F u w)) = out

theorem Triple.cat {u p k w v' q out r s j endw}
    (h : Triple u p k w v' q out) (g : Triple v' q k r s j endw) :
    Triple u p k (w ++ r) s j (out ++ endw) := by
  constructor <;> simp only [splitF, exit_append, h.c, h.mid, h.last, h.result,
    g.c, g.mid, g.last, g.result]

def tiles : Nat → Word
  | 0 => []
  | n+1 => W ++ tiles n

def counter (n : Nat) := tiles (2^n)

theorem plus (n : Nat) (p k : Bool) :
    Triple false p k (tiles n) false p (if kill p k then [] else tiles (2*n)) := by
  induction n with
  | zero => simp only [Nat.mul_zero,tiles,ite_self]; constructor <;> simp [F,tiles,exitBit]
  | succ n ih =>
    have h : Triple false p k W false p (if kill p k then [] else W ++ W) := by
      refine ⟨rfl, ?_, ?_, (tile p k).1⟩
      · cases p <;> rfl
      · cases p <;> cases k <;> rfl
    rw [Nat.mul_succ]
    cases hk : kill p k <;> simpa [hk,tiles] using h.cat ih

theorem minus (n : Nat) (p k : Bool) :
    Triple true p k (tiles (2*n)) true p (tiles n) := by
  induction n with
  | zero => constructor <;> simp [F,tiles,exitBit]
  | succ n ih =>
    have h : Triple true p k (W ++ W) true p W := by
      refine ⟨rfl, ?_, ?_, (tile p k).2.1⟩
      · cases p <;> rfl
      · cases p <;> cases k <;> rfl
    rw [Nat.mul_succ]
    simpa only [tiles,List.append_assoc] using h.cat ih

theorem update_counter (n : Nat) (s p k : Bool)
    (live : kill p k = false) (pos : s = true → n ≠ 0) :
    Triple s p k (counter n) s p (counter (adjust n s)) := by
  cases s with
  | false =>
    simpa [live,adjust,counter,Nat.pow_succ,Nat.mul_comm] using plus (2^n) p k
  | true =>
    cases n with
    | zero => exact (pos rfl rfl).elim
    | succ n => simpa [adjust,counter,Nat.pow_succ,Nat.mul_comm] using minus (2^n) p k

theorem hit (p k : Bool) :
    Triple true p k (counter 0) true (!p) (if p then [] else counter 0) := by
  cases p <;> cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩

-- In the erasing case k is false. Each cell then leaves an extra e,
-- so a *pair* of erased cells preserves its live length parity.
def bitE (x : Bool) : Word := e :: pad x
def faceD (ghost x : Bool) := if ghost then bitE x else dCell x
def faceI (ghost x : Bool) := if ghost then bitE x else iCell x
def dial (m : Mask) (time : Int) (ghost : Bool) : List Bool → Word
  | [] => []
  | x::xs => faceD ghost x ++ dial (delta m) time ghost xs ++ faceI ghost (x ^^ m (time-1))

-- The correction k affects both faces. The input to the nested pair
-- depends on the old left bit x, independently of this correction.
def advance (k u : Bool) : List Bool → List Bool
  | [] => []
  | x::xs => (u ^^ k) :: advance k (u ^^ x) xs

@[simp] theorem advance_length (k u : Bool) (xs : List Bool) :
    (advance k u xs).length = xs.length := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih => simp [advance,ih]

theorem d_trans (x u p k : Bool) :
    Triple u p k (dCell x) (u ^^ x) p (faceD (kill p k) (u ^^ k)) := by
  cases x <;> cases u <;> cases p <;> cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem i_trans (x u p k : Bool) :
    Triple u p k (iCell x) (u ^^ x) p (faceI (kill p k) (u ^^ x ^^ k)) := by
  cases x <;> cases u <;> cases p <;> cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem dial_step (m : Mask) (time : Int) (ss : List Bool)
    (hz : ∀ j, differences ss.length m j = false) (u p k : Bool) :
    Triple u p k (dial m time false ss) (u ^^ m time) p
      (dial m (time+1) (kill p k) (advance k u ss)) := by
  induction ss generalizing u m with
  | nil =>
    have h : m time = false := hz time
    rw [h,Bool.xor_false]
    constructor <;> simp [F,dial,advance,exitBit]
  | cons x xs ih =>
    have h := (d_trans x u p k).cat (ih (delta m) hz (u ^^ x))
    have g := h.cat (i_trans (x ^^ m (time-1)) _ p k)
    have eq : (u ^^ x ^^ delta m time ^^ (x ^^ m (time-1))) = (u ^^ m time) := by
      unfold delta
      cases u <;> cases x <;> cases m time <;> cases m (time-1) <;> rfl
    rw [eq] at g
    have right : (u ^^ m time ^^ k) = (u ^^ k ^^ m time) := by
      cases u <;> cases k <;> cases m time <;> rfl
    rw [right] at g
    simp only [dial,advance,Int.add_sub_cancel]
    exact g

theorem dial_ghost (m : Mask) (time : Int) (ss : List Bool) (u : Bool) :
    exitBit u (dial m time true ss) = exitBit u (dial m time false ss) ∧
    ∀ c ∈ dial m time true ss, c = e := by
  induction ss generalizing u m with
  | nil => simp [dial]
  | cons x xs ih =>
    have flip (v : Bool) (w : Word) : exitBit (!v) w = !(exitBit v w) := by
      induction w generalizing v with
      | nil => rfl
      | cons _ _ h => exact h _
    have hD (x' u' : Bool) : exitBit u' (faceD true x') = !(exitBit u' (faceD false x')) := by
      cases x' <;> cases u' <;> rfl
    have hI (x' u' : Bool) : exitBit u' (faceI true x') = !(exitBit u' (faceI false x')) := by
      cases x' <;> cases u' <;> rfl
    constructor
    · simp only [dial,exit_append,hD,hI,(ih (delta m) _).1,flip,Bool.not_not]
    · have onlyE (x' : Bool) : ∀ c ∈ bitE x', c = e := by
        cases x' <;> simp [bitE,pad]
      simp only [dial, List.mem_append]
      rintro c ((hd | hm) | hi)
      · exact onlyE _ c hd
      · exact (ih (delta m) u).2 c hm
      · exact onlyE _ c hi

end Tag12
