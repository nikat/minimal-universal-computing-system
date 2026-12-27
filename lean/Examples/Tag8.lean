module

import Solution
public import Examples.Compact

/-! The same input template can support both outcomes. -/

namespace Tag8.Examples

open Tag9 (File PartialRecursive)

/-- A nullary function has a fixed initial word. -/
example : ∃ w : Eight.Word, FirstReport w 0 := by
  obtain ⟨t,ht⟩ := eight_symbols.2 (PartialRecursive.zero (n:=0))
  exact ⟨t.render Fin.elim0, ((ht Fin.elim0).1 0).mpr rfl⟩

/-- Minimize the constant-in-the-search-variable function (i,x) ↦ x.
Zero succeeds immediately and every positive input runs forever. -/
example : ∃ t : Template (Fin 1), ∀ x : File (Fin 1),
    (x 0 = 0 → FirstReport (t.render x) 0) ∧
    (0 < x 0 → Diverges (t.render x)) := by
  have search := PartialRecursive.mu (n:=1) (.proj 1)
  obtain ⟨t,ht⟩ := eight_symbols.2 search
  refine ⟨t,fun x => ⟨fun hx => ((ht x).1 0).mpr ?_,fun hx => (ht x).2.mpr ?_⟩⟩
  · exact ⟨hx.symm,fun i h => (Nat.not_lt_zero i h).elim⟩
  · rintro ⟨v,hv,_⟩
    exact Nat.ne_of_lt hx hv

end Tag8.Examples

namespace Tag8.Compact

/-- Literal times in pair deletions, with the decoder checked at every step. -/
public theorem one : observe (word .read 0 0) 6529 = some 1 ∧
    run 10014 (word .read 0 0) = some [.b] ∧ FirstReport (word .read 0 0) 1 :=
  Replay.sound (by decide +kernel)

-- The same template on two other inputs, without replaying large queues.
example : FirstReport (word .read 0 1) 0 := returns .read 1
example : Diverges (word .read 1 0) := diverges .read 0 0

-- With the initial data of one, a different clock increments H.
example : FirstReport (word .inc 0 0) 0 := returns .inc 0
example : FirstReport (word .inc 0 1) 2 := returns .inc 1
example : Diverges (word .inc 1 0) := diverges .inc 0 0

-- The H guard can also change the trigger and both copies of Q.
example : FirstReport (word .dec 1 0) 1 := dec 0
example : FirstReport (checkpoint .dec 1 0) 1 := late 0
example : FirstReport (word .skip 0 1) 0 := returns .skip 0
example : Diverges (word .skip 0 0) := grows 0

end Tag8.Compact
