import Tag10.Machine

namespace Tag10
open Ten (Word)

/-- Observation at a literal 2-tag step. The decoder itself sees only the word. -/
def observe (w : Word) (t : Nat) := (run t w).bind decode

/-- The unique report is correct, every other observation is silent, and cleanup ends
at the designated singleton strictly after the first report. -/
def FirstReport (w : Word) (y : Nat) : Prop :=
  ∃ a b, a < b ∧ observe w a = some y ∧
    (∀ j, j ≠ a → observe w j = none) ∧
    (∀ j z, observe w j = some z → z = y) ∧
    run b w = some [Ten.Letter.e] ∧ run (b+1) w = none

theorem Returns.first {w : Word} {y : Nat} (h : Returns w y) : FirstReport w y := by
  obtain ⟨a,b,lt,⟨u,hu,du⟩,last,stop,ok⟩ := h
  have off (j) (ne : j ≠ a) : observe w j=none := by
    unfold observe
    cases e : run j w with
    | none => rfl
    | some v => exact ok j v e ne
  have yes : observe w a=some y := by simp [observe,hu,du]
  refine ⟨a,b,lt,yes,off,?_,last,stop⟩
  intro j z hj
  by_cases e : j=a
  · subst j;exact Option.some.inj (hj.symm.trans yes)
  · rw [off _ e] at hj;contradiction

variable {Q R E : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq E]
open SixSymbol (Machine File)
open ReversibleCounter (Standard)

def loadPair (p i : R) (code x : Nat) : File R :=
  fun r => if r = p then code else if r = i then x else 0

/-- The machine, the two input registers and the output register are fixed.
Only the two natural numbers vary. Use distinct input registers. -/
def initial (m : Machine Q R E) (std : Standard m) (p i o : R) (code x : Nat) : Word :=
  encode m (loadPair p i code x) o std

/-- Transfer any graph realized by a fixed two-input counter machine.
The source hypothesis contains no tag-system semantics. -/
theorem evaluation (m : Machine Q R E) (std : Standard m) (p i o : R)
    (graph : Nat → Nat → Nat → Prop)
    (realizes : ∀ code x y, graph code x y ↔ Outputs m (loadPair p i code x) o y)
    (code x : Nat) :
    (∀ y, graph code x y → FirstReport (initial m std p i o code x) y) ∧
    ((¬∃ y, graph code x y) → Diverges (initial m std p i o code x)) := by
  have h := universal m (loadPair p i code x) o std
  constructor
  · intro y hy
    exact ((h.1 y).mpr ((realizes code x y).mp hy)).first
  · intro no
    apply h.2.mpr
    rintro ⟨n,hn⟩
    exact no ⟨_, (realizes code x _).mpr ⟨n,hn,rfl⟩⟩

end Tag10
