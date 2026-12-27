module

public import Tag9.Consequences
public import Tag9.Replay

/-!
# Nine-letter 2-tag evaluation

* `Tag9.partial_recursive` applies to every arity in Kleene's definition.
* `Tag9.numbering` specializes the result to a program number and argument.
* `Tag9.halting_reduction` relates domains to ordinary length-based halting.
* `Tag9.universal` provides an explicit compiler for finite counter machines.
* `Tag9.Replay.sound` verifies the optimized literal trace checker.

The comparator-facing statement is `Tag9.nine_symbols` in `Solution.lean`.
-/
