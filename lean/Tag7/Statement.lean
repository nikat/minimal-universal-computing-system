module

public import Tag9.Statement

@[expose] public section

/-!
# Seven letters with natural halting

The counter language and the numerical functions are shared with Tag9.
Every step here deletes two letters, including steps at the end of a sweep.
-/

namespace Seven
inductive Letter where
  | D | d | G | a | b | z | e
  deriving DecidableEq, Repr
open Letter
abbrev Word := List Letter
def prod : Letter → Word
  | D => [d,z,z]
  | d => [z,G]
  | G => [z,z,D,D,D,D,z,z,D,D,D,e,D,e]
  | a => [b]
  | b => [e,a,e,a,e,a,e,a,a,z]
  | z => [e]
  | e => []

def step : Word → Option Word
  | [] | [_] => none
  | x :: _ :: xs => some (xs ++ prod x)

/-- One copy of the data tile. -/
def W := prod b

end Seven

namespace Tag7
open Seven Seven.Letter
open Tag9 (File)

/-- Concatenate n copies of the fixed data tile. -/
def tiles : Nat → Word
  | n+1 => W ++ tiles n
  | _ => []

/-- A template piece is constant text or a block whose exponent reads a
single input counter. The multiplier of that counter is fixed at four. -/
inductive Piece (R : Type) where
  | literal (w : Word)
  | counter (r : R) (base : Nat)

/-- A finite input format including a fixed initial cut of zero or one letter. -/
structure Template (R : Type) where
  skip : Bool
  pieces : List (Piece R)

/-- Fill the input format by substitution, without running the source. -/
def Template.render (u : Template R) (x : File R) : Word :=
  let w := u.pieces.flatMap fun
    | .literal text => text
    | .counter i base => tiles (2^(base + 4*x i))
  if u.skip then w.tail else w

/-- These letters suppress a report anywhere in the word. -/
def banned : Letter → Bool
  | .d | .G => true
  | _ => false

/-- Count a's between D's, omitting zero counts and any unfinished last group. -/
def scan : Nat → Word → List Nat
  | _, [] => []
  | n, .a :: r => scan (n+1) r
  | n, .D :: r => (if n = 0 then [] else [n]) ++ scan 0 r
  | n, _ :: r => scan n r

/-- The report can occur only at the front of a once-cut clock cell. -/
def marker : Word := [z,D]

/-- One output block and at least two low sentinels. -/
def readValue (x : Nat) (rest : List Nat) :=
  let j := (x/5).log2
  let n := (j-5)/4 + 2
  if 2 ≤ rest.length ∧ rest.all (· == 10) ∧
      5 ≤ j ∧ (j-5)%4 = 0 ∧ x = 5 * 2^j then some (Tag9.valuation n n) else none

/-- Only the current queue is visible to the decoder. -/
def decode (w : Word) : Option Nat :=
  if w.take marker.length = marker ∧ w.any banned = false then
    match scan 0 w with
    | [] => none
    | x::rest => readValue x rest
  else none

/-- Literal time in pair deletions. After halting there is no configuration. -/
def run : Nat → Word → Option Word
  | 0,w => some w
  | n+1,w => (step w).bind (run n)

/-- A report at time t, if present. -/
def observe (w : Word) (t : Nat) := (run t w).bind decode

/-- One correct report, silence at all other times and a strictly later
halt with precisely the singleton b. -/
def FirstReport (w : Word) (y : Nat) : Prop :=
  ∃ a b, a < b ∧ observe w a = some y ∧
    (∀ j, j ≠ a → observe w j = none) ∧
    (∀ j z, observe w j = some z → z = y) ∧
    run b w = some [Seven.Letter.b] ∧ run (b+1) w = none

/-- The queue has a successor forever and the decoder never reports. -/
def Diverges (w : Word) := ∀ n, ∃ v, run n w = some v ∧ decode v = none

end Tag7
