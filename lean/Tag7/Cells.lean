module

public import Tag7.Statement

@[expose] public section

namespace Seven
open Letter

def F : Bool → Word → Word
  | _, [] => []
  | false, [c] => prod c
  | false, c :: _ :: cs => prod c ++ F false cs
  | true, _ :: cs => F false cs
def bit (q : Bool) := if q then 1 else 0
def C := prod G
def cell (x : Nat) := C ++ List.replicate x e

set_option maxRecDepth 4096

theorem data_first :
    F false W = [b] ∧ F true W = [b,b,b,b,e] := by decide

theorem clock_lanes (q p : Bool) :
    (F q C).length % 2 = 1 ∧ (F p (F q C)).length % 2 = 1 := by
  cases q <;> cases p <;> decide

theorem clock_out (q p k : Bool) :
    F k (F p (F q C)) =
      (if k=p then cell (2-q.toNat-p.toNat) else
        e :: (List.replicate (2-q.toNat-p.toNat) C).flatten) := by
  cases q <;> cases p <;> cases k <;> decide

end Seven
