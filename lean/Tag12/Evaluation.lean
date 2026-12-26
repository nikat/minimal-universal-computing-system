import Tag12.Machine

namespace Tag12

/-- Observation at a literal 2-tag step. The decoder itself sees only the word. -/
def observe (w : Word) (t : Nat) := (run t w).bind decode

/-- The first report is correct, all later reports agree, and cleanup ends
at the designated singleton strictly after the first report. -/
def FirstReport (w : Word) (y : Nat) : Prop :=
  ∃ a b, a < b ∧ observe w a = some y ∧
    (∀ j, j < a → observe w j = none) ∧
    (∀ j z, observe w j = some z → z = y) ∧
    run b w = some [Sym.e] ∧ run (b+1) w = none

theorem Returns.first {w : Word} {y : Nat} (h : Returns w y) : FirstReport w y := by
  obtain ⟨a,b,lt,⟨u,hu,du⟩,last,stop,ok⟩ := h
  have correct (j z : Nat) (e : observe w j = some z) : z = y := by
    unfold observe at e
    cases hj : run j w with
    | none => rw [hj] at e; contradiction
    | some v =>
      rw [hj] at e
      change decode v = some z at e
      rcases ok j v hj with hq|hv
      · rw [hq] at e; contradiction
      · exact Option.some.inj (e.symm.trans hv)
  have earliest (n : Nat) (hn : observe w n = some y) :
      ∃ k, k ≤ n ∧ observe w k = some y ∧ ∀ j, j < k → observe w j = none := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hx : ∃ j, j < n ∧ observe w j = some y
      · obtain ⟨j,hj,ej⟩ := hx
        obtain ⟨k,le,ek,q⟩ := ih j hj ej
        exact ⟨k,by omega,ek,q⟩
      · refine ⟨n,Nat.le_refl _,hn,?_⟩
        intro j hj
        cases ej : observe w j with
        | none => rfl
        | some v =>
          exact (hx ⟨j,hj,by rw [ej,correct j v ej]⟩).elim
  obtain ⟨k,le,ek,q⟩ := earliest a (by simp [observe,hu,du])
  exact ⟨k,b,by omega,ek,q,correct,last,stop⟩

variable {Q R E : Type} [DecidableEq Q] [DecidableEq R] [DecidableEq E]
open SixSymbol (Machine File)
open ReversibleCounter (Standard)

def loadPair (p i : R) (code x : Nat) : File R :=
  fun r => if r = p then code else if r = i then x else 0

/-- The machine, the two input registers and the output register are fixed.
Only the two natural numbers vary. Use distinct input registers. -/
def initial (m : Machine Q R E) (std : Standard m) (p i o : R) (code x : Nat) (short : Bool := false) : Word :=
  encode m (loadPair p i code x) o std short

/-- Transfer any graph realized by a fixed two-input counter machine.
The source hypothesis contains no tag-system semantics. -/
theorem evaluation (m : Machine Q R E) (std : Standard m) (p i o : R)
    (graph : Nat → Nat → Nat → Prop)
    (realizes : ∀ code x y, graph code x y ↔ Outputs m (loadPair p i code x) o y)
    (code x : Nat) (short : Bool := false) :
    (∀ y, graph code x y → FirstReport (initial m std p i o code x short) y) ∧
    ((¬∃ y, graph code x y) → Diverges (initial m std p i o code x short)) := by
  have h := universal m (loadPair p i code x) o std short
  constructor
  · intro y hy
    exact ((h.1 y).mpr ((realizes code x y).mp hy)).first
  · intro no
    apply h.2.mpr
    rintro ⟨n,hn⟩
    exact no ⟨_, (realizes code x _).mpr ⟨n,hn,rfl⟩⟩

end Tag12
