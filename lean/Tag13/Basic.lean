namespace Tag13

inductive Sym
  | e | z | y | v | I | D | i | d | H | G | a | b | t
  deriving DecidableEq, Repr

open Sym

def prod : Sym → List Sym
  | e => []
  | z => [e]
  | y => [z]
  | v => [y, y, y, y]
  | I => [i, z, i, i]
  | D => [d, z, d, d]
  | i => [H]
  | d => [G]
  | H => [e, v, I, I]
  | G => [D, D, e, v]
  | a => [b]
  | b => [t]
  | t => [a, a, y, z, a, a, a, e, a, e, y, e, a, e, a, e]

def W : List Sym := prod t

-- F bit w is the word produced by the letters in positions of parity w.
def F : Bool → List Sym → List Sym
  | _, [] => []
  | false, x :: [] => prod x
  | false, x :: _ :: xs => prod x ++ F false xs
  | true, _ :: xs => F false xs

def F0 (xs : List Sym) : List Sym := F false xs
def F1 (xs : List Sym) : List Sym := F true xs

example : F0 W = [b, z, b, b, b, z, b, b] := by rfl
example : F1 W = [b, e, b] := by rfl
example : F0 [b, e, b] = [t, t] := by rfl
example : F1 [b, e, b] = [] := by rfl

def pass (lane : Bool) (xs : List Sym) : List Sym :=
  F lane xs

def dCell (x : Bool) : List Sym :=
  [D, D, e, v] ++ List.replicate (if x then 1 else 0) e

def iCell (x : Bool) : List Sym :=
  List.replicate (if x then 1 else 0) e ++ [e, v, I, I]

def kill (p k : Bool) : Bool := p && !k

theorem dCell_triplet (x u p k : Bool) :
    F k (F p (F u (dCell x))) =
      if kill p k then List.replicate (if u then 1 else 0) e else dCell u := by
  cases x <;> cases u <;> cases p <;> cases k <;> decide

theorem iCell_triplet (x u p k : Bool) :
    F k (F p (F u (iCell x))) =
      if kill p k then List.replicate (if Bool.xor u x then 1 else 0) e
      else iCell (Bool.xor u x) := by
  cases x <;> cases u <;> cases p <;> cases k <;> decide

example : F0 (F0 W) = [t, t, t, t] := by rfl
example : F1 (F0 W) = [e, t, e, t] := by rfl

theorem production_closed (x : Sym) : ∀ s ∈ prod x, s = e ∨ s = z ∨ s = y ∨
    s = v ∨ s = I ∨ s = D ∨ s = i ∨ s = d ∨ s = H ∨ s = G ∨
    s = a ∨ s = b ∨ s = t := by
  intro s hs
  cases s <;> simp

end Tag13
