module

public import Tag8.Statement

@[expose] public section

namespace Eight
open Letter

def F : Bool → Word → Word
  | _, [] => []
  | false, [c] => prod c
  | false, c :: _ :: cs => prod c ++ F false cs
  | true, _ :: cs => F false cs
def bit (q : Bool) := if q then 1 else 0
def C := prod G
def cell (x : Nat) := C ++ List.replicate x e
def kill (p k : Bool) := p && !k

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem clock_even (x q p : Bool) :
    (F q (cell (bit x))).length % 2 = 0 ∧
    (F p (F q (cell (bit x)))).length % 2 = 0 := by
  cases x <;> cases q <;> cases p <;> decide

theorem clock_out (x q p k : Bool) :
    F k (F p (F q (cell (bit x)))) =
      (if kill p k then List.replicate (1 + bit q) e
       else cell (bit (q != k))) := by
  cases x <;> cases q <;> cases p <;> cases k <;> decide

theorem data_first :
    F false W = [b,b,b,b,e] ∧ F true W = [b] := by decide

theorem data_mid (p : Bool) :
    F p (F false W) = W ++ W ∧
    F p (F true W) = (if p then [] else W) := by
  cases p <;> decide

theorem data_pair (p : Bool) :
    F p (F false (W ++ W)) = W ++ W ++ W ++ W ∧
    F p (F true (W ++ W)) = W := by
  cases p <;> decide

def runSteps : Nat → Word → Word
  | 0, w => w
  | n+1, w =>
    match step w with
    | some s => runSteps n s
    | none => w

theorem tail :
    step [b] = none ∧ step [b,b,b] = some ([b] ++ W) ∧
    runSteps 12 [b,b,b] = [b] := by decide
end Eight
