module

public import Tag8.Consequences
public import Tag8.Replay
public import Tag8.Local.Size

/-!
# Eight-letter 2-tag evaluation

* `Tag8.partial_recursive` constructs a finite template for every arity.
* `Tag8.numbering` covers joint evaluation of a program number and input.
* `Tag8.halting_reduction` only uses ordinary length-based halting.
* `Tag8.universal` gives the explicit reduction from finite counter machines.
* `Tag8.Replay.sound` verifies the literal queue checker.

The comparator-facing results are `Tag8.eight_symbols` and `Tag8.local_minimum`
in `Solution.lean`. The latter only concerns tables with the listed identities.
-/
