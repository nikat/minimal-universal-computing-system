module
public import Tag7
public import Tag8
public import Tag9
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

namespace Tag9

/-- One ordinary nine-letter 2-tag system evaluates every partial recursive
function, of every finite arity. A single finite template for each function
encodes all its inputs. A defined result is reported exactly once before a
later halt at the singleton b. Undefined inputs run forever in silence. -/
theorem nine_symbols :
    (∃ letters : Nine.Word, letters.length = 9 ∧ letters.Nodup ∧ ∀ letter, letter ∈ letters) ∧
    ∀ {n : Nat} {g : Graph n}, PartialRecursive g →
      ∃ t : Template (Fin n), ∀ x : File (Fin n),
        (∀ v, FirstReport (t.render x) v ↔ g x v) ∧
        (Diverges (t.render x) ↔ ¬∃ v, g x v) := by
  exact ⟨⟨alphabet,alphabet_size⟩,partial_recursive⟩

end Tag9

namespace Tag8
open Tag9 (File)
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
        (Diverges (t.render x) ↔ ¬∃ v, g x v) := by
  exact ⟨⟨alphabet,alphabet_size⟩,partial_recursive⟩

end Tag8

/-- The fixed table attains the minimum for these local identities.
The lower bound allows arbitrary finite production lengths and does
not assert minimality among all universal 2-tag systems. -/
theorem Tag8.local_minimum :
    Tag8.Local.Identities Eight.prod Eight.Letter.e (Eight.prod Eight.Letter.G) Eight.W ∧
    ∀ {n : Nat} (P : Fin n → List (Fin n)) (e : Fin n) (C W : List (Fin n)),
      Tag8.Local.Identities P e C W → 8 ≤ n := by
  refine ⟨⟨rfl,by decide,?_,?_⟩,fun _ _ _ _ h => Tag8.Local.bound h⟩
  · intro q p k; cases q <;> cases p <;> cases k <;> rfl
  · intro q p; cases q <;> cases p <;> rfl

#print axioms Tag7.seven_symbols
#print axioms Tag8.eight_symbols
#print axioms Tag8.local_minimum
#print axioms Tag9.nine_symbols
#print axioms Tag10.simulation
#print axioms Tag10.encode
#print axioms Tag10.alphabet_size
