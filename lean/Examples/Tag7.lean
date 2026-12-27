module

public import Examples.SevenFinish
public import Tag8.Local.Statement

/-!
The earlier local lower bound uses a different clock equation.
For the new clock the all-zero choice of the three lanes gives C e e.
-/
namespace Tag7

public theorem different_clock : ¬ Tag8.Local.Identities Seven.prod .e Seven.C Seven.W := by
  intro h
  have bad := h.clock false false false
  revert bad
  decide

example : FirstReport (Compact.word 0 1) 0 := Compact.returns 1
example : FirstReport (Compact.word 0 2) 2 := Compact.returns 2

/-- The short cycle is the first member of an unbounded family. -/
public theorem Compact.loop : Diverges (Compact.word 1 0) := Compact.diverges 0 0

#print axioms Compact.returns
#print axioms Compact.diverges

end Tag7
