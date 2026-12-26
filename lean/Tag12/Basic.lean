-- The twelve productions and the finite identities for one cell or counter tile.
namespace Tag12
inductive Sym
  | e | z | y | I | D | i | d | H | G | a | b | t
  deriving DecidableEq, Repr
open Sym
abbrev Word := List Sym

def alphabet : Word := [e,z,y,I,D,i,d,H,G,a,b,t]

theorem alphabet_size :
    alphabet.length = 12 ∧ alphabet.Nodup ∧ ∀ c : Sym, c ∈ alphabet := by
  exact ⟨rfl, by decide, by intro c; cases c <;> decide⟩

def prod : Sym → Word
  | e => []
  | z => [e]
  | y => [z]
  | D => [z, y, d, z, z]
  | d => [G]
  | G => [D,D,D,z,D,D,y,D,e,z,e,y]
  | I => [y,i,z]
  | i => [H]
  | H => [y,z,y,y,y,I,I,I,I,z,I,I]
  | a => [b]
  | b => [t]
  | t => [a,a,y,z,a,a,a,e,a,e,y,e,a,e,a,e]

def F : Bool → Word → Word
  | _, [] => []
  | false, x :: [] => prod x
  | false, x :: _ :: xs => prod x ++ F false xs
  | true, _ :: xs => F false xs

def W := prod t
def pad (x : Bool) : Word := if x then [e] else []
def dCell (x : Bool) := prod G ++ pad x
def iCell (x : Bool) := pad x ++ prod H
def kill (p k : Bool) := p && !k

def EvenPasses (w : Word) (u p : Bool) : Prop :=
  (F u w).length % 2 = 0 ∧ (F p (F u w)).length % 2 = 0

theorem d_lens (x u p : Bool) :
    (dCell x).length % 2 = (if x then 1 else 0) ∧ EvenPasses (dCell x) u p := by
  unfold EvenPasses
  cases x <;> cases u <;> cases p <;> decide

theorem i_lens (x u p : Bool) :
    (iCell x).length % 2 = (if x then 1 else 0) ∧ EvenPasses (iCell x) u p := by
  unfold EvenPasses
  cases x <;> cases u <;> cases p <;> decide

theorem dCell_triplet (x u p k : Bool) :
    F k (F p (F u (dCell x))) =
      if kill p k then e :: pad u else dCell (Bool.xor u k) := by
  cases x <;> cases u <;> cases p <;> cases k <;> decide

theorem iCell_triplet (x u p k : Bool) :
    F k (F p (F u (iCell x))) =
      if kill p k then e :: pad (Bool.xor u x) else iCell (Bool.xor (Bool.xor u x) k) := by
  cases x <;> cases u <;> cases p <;> cases k <;> decide

theorem paired_bits (u m k : Bool) :
    Bool.xor (Bool.xor u k) (Bool.xor (Bool.xor u m) k) = m := by
  cases u <;> cases m <;> cases k <;> decide

theorem tile (p k : Bool) :
    F k (F p (F false W)) = (if kill p k then [] else W ++ W) ∧
    F k (F p (F true (W ++ W))) = W ∧
    F k (F p (F true W)) = (if p then [] else W) := by
  cases p <;> cases k <;> decide
end Tag12
