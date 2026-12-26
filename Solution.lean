module

public import Tag10.Simulation

@[expose] public section

namespace Tag10
open Ten (Word)
open History
variable {q r m : Nat}

/-- Total compiler. No instruction of the input program is run. -/
def encode (P : Machine q r m) (x : File (Fin r)) (o : Fin r) : Word :=
  initWord (ports q r m) (answer q m o) (code P) (stopKey P) (checkpoint m P.start x 0)

/-- Exact input/output equivalence, including every intermediate tag step. -/
theorem simulation (P : Machine q r m) (x : File (Fin r)) (o : Fin r) (std : P.Standard) :
    (∀ y, Returns (encode P x o) y ↔ P.Output o P.start x y) ∧
    (Diverges (encode P x o) ↔ ¬ ∃ y, P.Output o P.start x y) := by
  have init : atFile P o (checkpoint m P.start x 0) (encode P x o) := start_run ..
  have yes (y) (h : P.Output o P.start x y) : Returns (encode P x o) y :=
    (reports P o std h 0 _ init).real
  have no (h : ¬ ∃ y, P.Output o P.start x y) : Diverges (encode P x o) :=
    fun n => safe P o std n h 0 init n (Nat.le_refl n)
  constructor
  · intro y
    refine ⟨?_, yes y⟩
    intro hy
    by_cases h : ∃ v, P.Output o P.start x v
    · obtain ⟨v,hv⟩ := h
      exact hy.unique (yes v hv) ▸ hv
    · exact (incompatible (no h) hy).elim
  · refine ⟨?_, no⟩
    rintro hd ⟨v,hv⟩
    exact incompatible hd (yes v hv)

end Tag10

#print axioms Tag10.simulation
#print axioms Tag10.encode
#print axioms Tag10.alphabet_size
