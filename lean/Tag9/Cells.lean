-- Lean 4, finite lemmas only. No upstream files required.
-- The projection syntax follows Tag13.Basic.
import Std
namespace Nine
inductive Letter where
  | A | d | G | a | b | v | y | z | e
  deriving DecidableEq, Repr
open Letter
abbrev Word := List Letter
def prod : Letter → Word
  | A => [d,v,d,d,e,v,e,z,e,y,e,y]
  | d => [G]
  | G => [A,A,e,v,e,v,e,v,e,v]
  | a => [b]
  | b => [a,e,a,e,a,e,a,e,z,a]
  | v => [y]
  | y => [z]
  | z => [e]
  | e => []

def step : Word → Option Word
  | x :: _ :: xs => some (xs ++ prod x)
  | _ => none
def F : Bool → Word → Word
  | _, [] => []
  | false, [c] => prod c
  | false, c :: _ :: cs => prod c ++ F false cs
  | true, _ :: cs => F false cs
def bit (q : Bool) := if q then 1 else 0
def C := prod G
def W := prod b
def cell (x : Nat) := C ++ List.replicate x e
def kill (p k : Bool) := p && !k

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem clock_first (x : Fin 3) (q : Bool) :
    F q (cell x.val) = prod A ++ List.replicate (4 * bit q) y := by
  revert x
  cases q <;> decide

theorem clock_second (q p : Bool) :
    F p (F q C) = (if p then [y,G,y,e,z,z] else [G,G]) ++
      List.replicate (2 * bit q) z := by
  cases q <;> cases p <;> decide

theorem clock_out (q p k : Bool) :
    F k (F p (F q C)) = (if kill p k then [z,z] else C) ++
      List.replicate (bit q + bit p) e := by
  cases q <;> cases p <;> cases k <;> decide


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

theorem residue (q u : Bool) :
    F u ([z,z] ++ List.replicate (1 + bit q) e) = [e] := by
  cases q <;> cases u <;> decide

def runSteps : Nat → Word → Word
  | 0, w => w
  | n+1, w =>
    match step w with
    | some s => runSteps n s
    | none => w

theorem tail :
    step [b] = none ∧ step [b,b,b] = some ([b] ++ W) ∧
    runSteps 12 [b,b,b] = [b] := by decide
end Nine
