-- Lean 4, finite lemmas only. No upstream files required.
-- The projection syntax follows Tag13.Basic.
import Std
namespace Ten
inductive Letter where
  | A | d | G | a | b | t | v | y | z | e
  deriving DecidableEq, Repr
open Letter
abbrev Word := List Letter
def prod : Letter → Word
  | A => [d,v,d,d,e,v,e,z,e,y,e,y]
  | d => [G]
  | G => [A,A,e,v,e,v,e,v,e,v]
  | a => [b]
  | b => [t]
  | t => [a,a,y,a,a,e,a,e,a,e,y,e,a,e,a,e]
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
def W := prod t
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

theorem data_mid (p : Bool) :
    F false W = [b,z,b,b,b,z,b,b] ∧ F true W = [b,b] ∧
    F p (F false W) = (if p then [e,t,e,t] else [t,t,t,t]) ∧
    F p (F true W) = [t] ∧ F p (F true (W ++ W)) = [t,t] := by
  cases p <;> decide

theorem data_out (p k : Bool) :
    F k (F p (F false W)) = (if kill p k then [] else W ++ W) ∧
    F k (F p (F true W)) = (if k then [] else W) ∧
    F k (F p (F true (W ++ W))) = W := by
  cases p <;> cases k <;> decide

theorem cancel (p m n : Bool) :
    Bool.xor (Bool.xor p m) p = Bool.xor n (Bool.xor n m) := by
  cases p <;> cases m <;> cases n <;> decide

theorem residue (q u : Bool) :
    F u ([z,z] ++ List.replicate (1 + bit q) e) = [e] := by
  cases q <;> cases u <;> decide

theorem stop :
    step [e,e,e,e,e,e,e] = some [e,e,e,e,e] ∧
    step [e,e,e,e,e] = some [e,e,e] ∧ step [e,e,e] = some [e] ∧
    step [e] = none := by decide
end Ten
