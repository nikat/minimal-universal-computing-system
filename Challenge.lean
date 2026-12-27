module

public import Std

@[expose] public section

/-! Four fixed 2-tag evaluators using literal pair deletions. Tag10 takes a
counter program. Tag7, Tag8 and Tag9 evaluate partial recursive functions of any
arity by substituting their inputs in a fixed finite template. -/

namespace Ten

/-- The entire alphabet. Uppercase and lowercase letters are distinct. -/
inductive Letter where | A | d | G | a | b | t | v | y | z | e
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
  | v => [y] | y => [z] | z => [e] | e => []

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

/-- Count a's between A's, omitting zero counts and any unfinished last group. -/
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
  match c with | .up => v+1 | .stay => v | .down => v-1

/-- A finite program with q states, r registers and m transitions. Each edge tests
one register for zero or positivity and applies simultaneous unit updates. -/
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

/-- The solution supplies a total function computing the initial queue. -/
def encode (P : Machine q r m) (x : File (Fin r)) (o : Fin r) : Word := by sorry

/-- For every standard program and each chosen output register, the tag evaluator
returns exactly the finite outputs of the program. In the absence of a finite
output it runs forever without a readout, and conversely. -/
theorem simulation (P : Machine q r m) (x : File (Fin r)) (o : Fin r) (std : P.Standard) :
    (∀ y, Returns (encode P x o) y ↔ P.Output o P.start x y) ∧
    (Diverges (encode P x o) ↔ ¬ ∃ y, P.Output o P.start x y) := by sorry

end Tag10

/-! The nine-letter system. At arity two the arguments can be a program
number and its input. The table and decoder are independent of both. -/

namespace Nine

/-- The case-sensitive alphabet. -/
inductive Letter where | A | d | G | a | b | v | y | z | e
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
  | v => [y] | y => [z] | z => [e] | e => []

/-- Delete two letters and append the production of the first. Short words halt. -/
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

/-- A literal word or a data block whose exponent depends on one input. -/
inductive Piece (R : Type) where
  | literal (w : Word) | counter (r : R) (base : Nat)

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

/-- Report y exactly once, stay silent otherwise, then halt on the singleton b. -/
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
def prepend {n : Nat} (v : Nat) (x : File (Fin n)) : File (Fin (n+1)) := Fin.cases v x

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
  | mu {n} {f : Graph (n+1)} : PartialRecursive f →
      PartialRecursive (n:=n) (fun x v => f (prepend v x) 0 ∧
        ∀ i, i < v → ∃ w, 0 < w ∧ f (prepend i x) w)

/-- One fixed nine-letter 2-tag table evaluates every partial recursive function.
A single template handles all inputs. A defined value is reported once before
halting at b. An undefined input runs forever without a report. -/
theorem nine_symbols :
    (∃ letters : Nine.Word, letters.length = 9 ∧ letters.Nodup ∧ ∀ letter, letter ∈ letters) ∧
    ∀ {n : Nat} {g : Graph n}, PartialRecursive g →
      ∃ t : Template (Fin n), ∀ x : File (Fin n),
        (∀ v, FirstReport (t.render x) v ↔ g x v) ∧
        (Diverges (t.render x) ↔ ¬∃ v, g x v) := by sorry

end Tag9

namespace Eight
inductive Letter where
  | D | d | G | a | b | y | z | e
  deriving DecidableEq, Repr
open Letter
abbrev Word := List Letter
def prod : Letter → Word
  | D => [z,y,d,z,z]
  | d => [G]
  | G => [D,D,D,z,D,D,y,D,e,z,e,y]
  | a => [b]
  | b => [a,e,a,e,a,e,a,e,z,a]
  | y => [z]
  | z => [e]
  | e => []

def step : Word → Option Word
  | [] | [_] => none
  | x :: _ :: xs => some (xs ++ prod x)

/-- One copy of the data tile. -/
def W := prod b

end Eight

namespace Tag8
open Eight Eight.Letter
open Tag9 (File)

/-- Concatenate n copies of the fixed data tile. -/
def tiles : Nat → Word
  | n+1 => W ++ tiles n
  | 0 => []

/-- A template piece is constant text or a block whose exponent reads a
single input counter. The multiplier of that counter is fixed at eight. -/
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
    | .counter i base => tiles (2^(base + 8*x i))
  if u.skip then w.tail else w

/-- These letters suppress a report anywhere in the word. -/
def banned : Letter → Bool
  | .d | .G | .b => true
  | _ => false

/-- Count a's between D's, omitting zero counts and any unfinished last group. -/
def scan : Nat → Word → List Nat
  | _, [] => []
  | n, .a :: r => scan (n+1) r
  | n, .D :: r => (if n = 0 then [] else [n]) ++ scan 0 r
  | n, _ :: r => scan n r

/-- Look for a cut four-tile trigger and the first D of the clock. -/
def marker : Word := (tiles 4).tail ++ [D]

/-- Two equal output groups, followed by a positive even number of tens. -/
def readValue (x y : Nat) (rest : List Nat) :=
  let j := (y/5).log2
  let n := (j-7)/8 + 2
  if x = y ∧ 2 ≤ rest.length ∧ rest.length % 2 = 0 ∧ rest.all (· == 10) ∧
      7 ≤ j ∧ (j-7)%8 = 0 ∧ y = 5 * 2^j then some (Tag9.valuation n n) else none

/-- Only the current queue is visible to the decoder. -/
def decode (w : Word) : Option Nat :=
  if w.take marker.length = marker ∧ w.any banned = false then
    match scan 0 (w.drop marker.length) with
    | [] => none
    | x::v::rest => readValue x v rest
    | [_] => none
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
    run b w = some [Eight.Letter.b] ∧ run (b+1) w = none

/-- The queue has a successor forever and the decoder never reports. -/
def Diverges (w : Word) := ∀ n, ∃ v, run n w = some v ∧ decode v = none

open Tag9 (Graph PartialRecursive)

/-- One fixed eight-letter 2-tag table evaluates every partial recursive function.
For each function a single finite template handles all inputs. A defined result
is reported exactly once before a later halt at the singleton b. An undefined
input runs forever without a report. -/
theorem eight_symbols :
    (∃ letters : Eight.Word, letters.length = 8 ∧ letters.Nodup ∧ ∀ letter, letter ∈ letters) ∧
    ∀ {n : Nat} {g : Graph n}, PartialRecursive g →
      ∃ t : Template (Fin n), ∀ x : File (Fin n),
        (∀ v, FirstReport (t.render x) v ↔ g x v) ∧
        (Diverges (t.render x) ↔ ¬∃ v, g x v) := by sorry

end Tag8

namespace Tag8.Local
variable {α : Type}

def select (q : Bool) : List α → List α
  | [] => []
  | a::w => if q then select false w else a :: select true w

def sweep (P : α → List α) (q : Bool) (w : List α) := (select q w).flatMap P

/-- Eight clock equations, four data equations, and an eraser.
There is no bound on the lengths of productions, C or W. -/
structure Identities (P : α → List α) (e : α) (C W : List α) : Prop where
  erase : P e = []
  nonempty : W ≠ []
  clock : ∀ q p k : Bool, sweep P k (sweep P p (sweep P q C)) =
    if p && !k then List.replicate (if q then 2 else 1) e
    else if q == k then C else C ++ [e]
  data : ∀ q p : Bool, sweep P p (sweep P q (W ++ W)) =
    if q then W else W ++ W ++ W ++ W

end Tag8.Local

/-- The fixed table attains the minimum for these local identities.
The lower bound allows arbitrary finite production lengths and does
not assert minimality among all universal 2-tag systems. -/
theorem Tag8.local_minimum :
    Tag8.Local.Identities Eight.prod Eight.Letter.e (Eight.prod Eight.Letter.G) Eight.W ∧
    ∀ {n : Nat} (P : Fin n → List (Fin n)) (e : Fin n) (C W : List (Fin n)),
      Tag8.Local.Identities P e C W → 8 ≤ n := by sorry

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

open Tag9 (Graph PartialRecursive)

/-- One fixed table, a fixed decoder and one fixed input format per
partial recursive function. There is exactly one correct report and then
a later halt at the singleton b, or infinite execution in silence. -/
theorem seven_symbols :
    (∃ letters : Seven.Word, letters.length = 7 ∧ letters.Nodup ∧ ∀ letter, letter ∈ letters) ∧
    ∀ {n : Nat} {g : Graph n}, PartialRecursive g →
      ∃ t : Template (Fin n), ∀ x : File (Fin n),
        (∀ v, FirstReport (t.render x) v ↔ g x v) ∧
        (Diverges (t.render x) ↔ ¬∃ v, g x v) := by sorry

end Tag7
