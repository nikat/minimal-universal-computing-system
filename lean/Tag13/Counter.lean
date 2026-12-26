import Tag13.Basic

namespace Tag13

open Sym

def A : List Sym := F0 W
def B : List Sym := F1 W


example : A = [b, z, b, b, b, z, b, b] := by decide
example : B = [b, e, b] := by decide

theorem plus_single (p k : Bool) :
    F k (F p A) = if kill p k then [] else W ++ W := by
  cases p <;> cases k <;> decide

theorem minus_pair (p k : Bool) :
    F k (F p (B ++ B)) = W := by
  cases p <;> cases k <;> decide

theorem minus_at_zero (p k : Bool) :
    F k (F p B) = if p then [] else W := by
  cases p <;> cases k <;> decide


end Tag13
