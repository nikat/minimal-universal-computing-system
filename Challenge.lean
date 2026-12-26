module

public import Std

@[expose] public section

/-!
A fixed ten-letter 2-tag evaluator. Only the initial word depends on the
source program, its input and the selected output register. All observations
below concern ordinary individual tag steps, including intermediate words.
-/

namespace Ten

/-- The entire alphabet. Uppercase and lowercase letters are distinct. -/
inductive Letter where
  | A | d | G | a | b | t | v | y | z | e
  deriving DecidableEq, Repr
open Letter

/-- The queue, with its front at the head of the list. -/
abbrev Word := List Letter

/-- The fixed production table, including the erasing rule for e. -/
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

/-- Delete two letters and append the production of the first. Short words halt. -/
def step : Word → Option Word
  | x :: _ :: xs => some (xs ++ prod x)
  | _ => none

end Ten

namespace Tag10
open Ten Ten.Letter

/-- These transient letters prevent a readout. -/
def banned : Letter → Bool
 | .d | .G | .b | .t => true
 | _ => false

/-- Count lowercase a between uppercase A delimiters, ignoring other letters.
Emit only nonempty counts closed by a delimiter. The initial count is zero. -/
def scan : Nat → Word → List Nat
 | _, [] => []
 | n, .a :: r => scan (n+1) r
 | n, .A :: r => (if n = 0 then [] else [n]) ++ scan 0 r
 | n, _ :: r => scan n r

/-- Recognize a marker of length eight followed by a count of the form 2^(4v+5). -/
def readValue (x y : Nat) :=
  let v := (y.log2-5)/4
  if x = 8 ∧ y = 2^(4*v+5) then some v else none

/-- Read only the current word. No clock, program or previous observation is used. -/
def decode (w : Word) : Option Nat :=
  if w.head? = some A ∧ w.any banned = false then
    match scan 0 w with
    | x::z1::_ => readValue x z1
    | _ => none
  else none

/-- Configuration after exactly n steps, or none if execution stopped earlier. -/
def run : Nat → Word → Option Word
 | 0,w => some w
 | n+1,w => (step w).bind (run n)

/-- Every time has a configuration and the decoder always stays silent. -/
def Diverges (w : Word) := ∀ n, ∃ v, run n w = some v ∧ decode v = none

/-- Read v at exactly one time, then halt strictly later on the singleton e.
All other configurations have no readout, even of the same value. -/
def Returns (w : Word) (v : Nat) :=
  ∃ a b, a < b ∧ (∃ u, run a w = some u ∧ decode u = some v) ∧
    run b w = some [Ten.Letter.e] ∧ run (b+1) w = none ∧
    ∀ n u, run n w = some u → n ≠ a → decode u = none

/-- An enumeration of the symbols used by the rules. -/
def alphabet : Word := [.A,.d,.G,.a,.b,.t,.v,.y,.z,.e]

/-- There are exactly ten letters, with no omissions or repetitions. -/
theorem alphabet_size : alphabet.length = 10 ∧ alphabet.Nodup ∧ ∀ c : Letter, c ∈ alphabet := by sorry

/-- A natural number for each register. -/
abbrev File (α : Type) := α → Nat

/-- Allowed unit updates to a register. -/
inductive Change | up | down | stay deriving DecidableEq

/-- Update one value. Standard programs never decrement zero. -/
def applyChange (c : Change) (v : Nat) : Nat :=
  match c with
  | .up => v+1
  | .stay => v
  | .down => v-1

/-- A finite counter program with q states, r registers and m numbered transitions.
Each transition tests one register for zero or positivity and gives a simultaneous
unit change for each register. Duplicate an unconditional edge with complementary
tests. The ordinary single-register instructions are a special case. -/
structure Machine (q r m : Nat) where
  start : Fin q
  halt : Fin q
  src : Fin m → Fin q
  dst : Fin m → Fin q
  test : Fin m → Fin r
  zero : Fin m → Bool
  write : Fin m → Fin r → Change

namespace Machine
variable {q r m : Nat} (P : Machine q r m)

/-- The guard is checked in the old register file. -/
def enabled (s : Fin q) (x : File (Fin r)) (i : Fin m) : Prop :=
  s = P.src i ∧ (x (P.test i) = 0 ↔ P.zero i = true)

/-- Determinism, progress and no attempted decrement of zero. Execution stops
on first reaching the designated halt state, independently of its outgoing edges. -/
def Standard : Prop :=
  ∀ s x, s ≠ P.halt →
    (∃ i, ∀ j, P.enabled s x j ↔ j = i) ∧
    (∀ i, P.enabled s x i → ∀ d, P.write i d = .down → 0 < x d)

/-- The register file after taking edge i. -/
def update (i : Fin m) (x : File (Fin r)) : File (Fin r) :=
  fun d => applyChange (P.write i d) (x d)

/-- A finite execution ending at halt with y in register o. -/
inductive Output (o : Fin r) : Fin q → File (Fin r) → Nat → Prop where
  | done (x) : Output o P.halt x (x o)
  | next {s x y} (i : Fin m) : s ≠ P.halt → P.enabled s x i →
      Output o (P.dst i) (P.update i x) y → Output o s x y

end Machine

variable {q r m : Nat}

/-- A single total Lean function producing the initial queue from finite data.
Its implementation is supplied by the solution. -/
def encode (P : Machine q r m) (x : File (Fin r)) (o : Fin r) : Word := by sorry

/-- For every standard program and each chosen output register, the tag evaluator
returns exactly the finite outputs of the program. In the absence of a finite
output it runs forever without a readout, and conversely. -/
theorem simulation (P : Machine q r m) (x : File (Fin r)) (o : Fin r) (std : P.Standard) :
    (∀ y, Returns (encode P x o) y ↔ P.Output o P.start x y) ∧
    (Diverges (encode P x o) ↔ ¬ ∃ y, P.Output o P.start x y) := by sorry

end Tag10
