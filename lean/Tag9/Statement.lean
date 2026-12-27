module

public import Std

@[expose] public section

/-!
# A fixed ordinary 2-tag evaluator with nine letters

All definitions in the headline statement are given here. The finite
input template may depend on the partial recursive function. It is
fixed before the numerical input is supplied. For arity two the two
arguments can be a program number and its input.
-/

namespace Nine

/-- The case-sensitive alphabet. -/
inductive Letter where
  | A | d | G | a | b | v | y | z | e
  deriving DecidableEq, Repr

open Letter

/-- The entire configuration of the tag system. -/
abbrev Word := List Letter

/-- The nine productions. The letter e and the empty word are distinct. -/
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

/-- Delete the leading pair and append the first letter's production.
There is no successor at length zero or one. -/
def step : Word → Option Word
  | [] | [_] => none
  | x :: _ :: xs => some (xs ++ prod x)

/-- The data tile. -/
def W := prod b

end Nine

namespace Tag9
open Nine Nine.Letter

/-- A register file assigns a natural number to each register. -/
abbrev File (R : Type) := R → Nat

/-- Concatenate n copies of the fixed data tile. -/
def tiles : Nat → Word
  | 0 => []
  | n+1 => W ++ tiles n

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
  | .d | .G | .b => true
  | _ => false

/-- Count a's between A's, omitting zero counts and any unfinished last group. -/
def scan : Nat → Word → List Nat
  | _, [] => []
  | n, .a :: r => scan (n+1) r
  | n, .A :: r => (if n = 0 then [] else [n]) ++ scan 0 r
  | n, _ :: r => scan n r

/-- Count successive divisions by two, bounded by the first argument. -/
def valuation : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n => if n%2 = 0 then valuation fuel (n/2) + 1 else 0

/-- Accept exactly the counts 20, 5 times 2^(6+4H), then a positive
even number of tens. Read the exponent of two in H+2. -/
def readValue (x y : Nat) (rest : List Nat) :=
  let j := (y/5).log2
  let n := (j-6)/4 + 2
  if x = 20 ∧ 2 ≤ rest.length ∧ rest.length % 2 = 0 ∧ rest.all (· == 10) ∧
      6 ≤ j ∧ (j-6)%4 = 0 ∧ y = 5 * 2^j then some (valuation n n) else none

/-- The decoder sees just the current word. -/
def decode (w : Word) : Option Nat :=
  if w.head? = some A ∧ w.any banned = false then
    match scan 0 w with
    | [] | [_] => none
    | x::z1::r => readValue x z1 r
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
    run b w = some [Nine.Letter.b] ∧ run (b+1) w = none

/-- The queue has a successor forever and the decoder never reports. -/
def Diverges (w : Word) := ∀ n, ∃ v, run n w = some v ∧ decode v = none

/-- A numerical relation of finite arity. An undefined input has no result. -/
abbrev Graph (n : Nat) := File (Fin n) → Nat → Prop

/-- Prepend one argument. -/
def prepend {n : Nat} (v : Nat) (x : File (Fin n)) : File (Fin (n+1)) :=
  Fin.cases v x

/-- Primitive recursion on the first argument. The step receives the
previous value, the iteration index and the unchanged parameters. -/
inductive Iteration {n : Nat} (base : Graph n) (step : Graph (n+2))
    (x : File (Fin n)) : Nat → Nat → Prop where
  | start {v} : base x v → Iteration base step x 0 v
  | next {i u v} : Iteration base step x i u → step (prepend u (prepend i x)) v →
      Iteration base step x (i+1) v

/-- The partial recursive functions in relational form. Composition requires
every inner call to finish. Unbounded search for the first zero requires
a defined, positive result at every smaller argument. -/
inductive PartialRecursive : {n : Nat} → Graph n → Prop where
  | zero {n} : PartialRecursive (n:=n) (fun _ v => v = 0)
  | succ : PartialRecursive (n:=1) (fun x v => v = x 0 + 1)
  | proj {n} (i : Fin n) : PartialRecursive (fun x v => v = x i)
  | comp {m n} {f : Graph m} {g : Fin m → Graph n} :
      PartialRecursive f → (∀ i, PartialRecursive (g i)) →
      PartialRecursive (n:=n) (fun x v => ∃ y, (∀ i, g i x (y i)) ∧ f y v)
  | prec {n} {f : Graph n} {g : Graph (n+2)} :
      PartialRecursive f → PartialRecursive g →
      PartialRecursive (n:=n+1) (fun x v => Iteration f g (fun i => x i.succ) (x 0) v)
  | mu {n} {f : Graph (n+1)} :
      PartialRecursive f →
      PartialRecursive (n:=n) (fun x v => f (prepend v x) 0 ∧
        ∀ i, i < v → ∃ w, 0 < w ∧ f (prepend i x) w)

end Tag9
