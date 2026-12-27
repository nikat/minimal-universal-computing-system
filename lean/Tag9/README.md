# Nine-letter 2-tag evaluation in Lean

[Nine-letter research draft](https://github.com/nikat/minimal-universal-computing-system/blob/1007d7eb0bf0219979a795e9113d85ab0069398e/papers/tag9/v1/Tag9.pdf) · [Experiments](../../experiments/tag9/README.md) · [Challenge](../../Challenge.lean) · [Solution](../../Solution.lean) · [Examples](../Examples/Tag9.lean)

## What the theorem says

`Tag9.nine_symbols` proves the size of the alphabet and a uniform evaluation
theorem. Fix a partial recursive function of any finite arity. There is one
finite template for all its inputs. Each input fills the template to produce
an ordinary word. From then on, just the following table acts on that word.

| Letter | Production | Letter | Production | Letter | Production |
| --- | --- | --- | --- | --- | --- |
| `A` | `dvddevezeyey` | `a` | `b` | `v` | `y` |
| `d` | `G` | `b` | `aeaeaeaeza` | `y` | `z` |
| `G` | `AAevevevev` | `e` | empty word | `z` | `e` |

Each step deletes the front two letters and appends the production of the
first. A word of length zero or one has no successor. The decoder sees only
the current word. For a defined input it reports the result exactly once.
Every other time is silent, and at a strictly later time the system reaches
the singleton `b`. On an undefined input there is a word at every finite time
and the decoder never reports.

The order of the quantifiers matters. The template is fixed **before** the
input. Each piece is a literal word or a block of `2^(base + 4*x[i])` copies
of the production of `b`. A fixed bit permits dropping the first letter.
This gives a total input map by finite substitution, with no search for a
halting time. Physical words can be extremely large.

## From the theorem to its consequences

[Statement](Statement.lean) defines partial recursive graphs on `Fin n → Nat`
using zero, successor, projections, composition, primitive recursion and
unbounded minimization. Composition requires every inner call to finish.
A search returning `v` needs a zero at `v` and a defined positive result
at every smaller candidate. [Consequences](Consequences.lean) proves
single-valuedness and gives two useful specializations.

* `Tag9.numbering` uses the jointly partial recursive evaluation graph
  `φ(p,x)`. One template covers all program numbers and all arguments.
  No separate hypothesis about a counter-machine interpreter is needed.
* `Tag9.halting_reduction` reduces the domain of each partial recursive
  function to ordinary length-based halting. `Tag9.stopsBy_iff` proves the
  bounded test for arbitrary initial words.

This formulation takes partial recursion as the definition of numerical
computability. It does not develop acceptable numberings, prove equivalence
with a separate computability library or address the eight-letter question.

## Proof map

1. [Primitive](Primitive.lean) proves `While.realizable` by induction on the
   six schemes. [Composition](Composition.lean), [Recursion](Recursion.lean)
   and [Search](Search.lean) track scratch registers and preserve the inputs.
   [Control](Control.lean) enumerates the finite program locations and
   [ExecuteWhile](ExecuteWhile.lean) proves both directions of execution.
2. [Machine](Machine.lean) defines deterministic counter programs with
   increment, guarded decrement, zero and positive tests, and skip.
   [History](History.lean) and [HistoryRun](HistoryRun.lean) make them
   reversible. With `N` edges, edge `i` sends the history `h` to
   `N*h + N - i`. The original draft used `N+1` increment stations. Here `N` suffice,
   and there is no transition to simulate if `N = 0`. The entry can have
   incoming edges.
3. [Packing](Packing.lean) and [Transfer](Transfer.lean) empty each source
   register into the history, taking the output last. A register containing
   `v` transforms `h` into `H` with `H+2 = 2^v * (2*h+3)`. The decoder
   recovers `v` by counting factors of two in `H+2`.
4. [Passes](Passes.lean) uses reversible control to select an edge, apply
   it and reset its latch. [Banking](Banking.lean) orders and pads the
   counters. [Gate](Gate.lean) and [Panel](Panel.lean) implement conditional
   updates with a clock of period three and data of period two.
5. [Seed](Seed.lean) constructs the clock by binary differences.
   [Signal](Signal.lean) verifies the register signals and [Rest](Rest.lean)
   restores the exponents on continuing runs. [Final](Final.lean),
   [Cleanup](Cleanup.lean) and [Tail](Tail.lean) give the report, erasures
   and final singleton. [Execution](Execution.lean) accounts for every
   individual step, including the times inside a sweep.
6. [Compile](Compile.lean) defines `Tag9.compile` and `Tag9.encode` for
   arbitrary standard counter machines. [Universal](Universal.lean)
   proves their exact input/output behavior. [Evaluator](Evaluator.lean)
   combines the two compilers to obtain `Tag9.partial_recursive`.

## Reproduce

From the repository root with Lean 4.37.1 and Python 3, run

```sh
lake build
python3 scripts/check_tag9_seeds.py
python3 scripts/check_tag9_seeds.py --extended
```

The [Lean seed generator](../Examples/Seeds.lean) builds the nine small
gate-level examples. The [check](../../scripts/check_tag9_seeds.py) compares
their contents byte for byte with the [archived words](../../experiments/tag9/examples).
The default check also replays `one` and `zero` to their terminal words.
The extended check replays all seven finite traces in
[checks.txt](../../experiments/tag9/checks.txt).
It checks the exact report time, reported value, silence at every other
time and the terminal letter at the stated time. For `twice` and `loop` it
checks only the initial words. [Replay](Replay.lean) proves the correctness
of the two-list queue and the cached count of letters blocking a report.
The universality proof does not depend on these tests.

For the sandboxed three-kernel
check on Linux, follow the [verification guide](../README.md).

The proof uses Std and local modules only. [Cells](Cells.lean) adapts the
local identities in the [earlier draft](https://github.com/nikat/minimal-universal-computing-system/tree/1007d7eb0bf0219979a795e9113d85ab0069398e/papers/tag9/v1). The sweep and clock proofs build on
the [earlier Tag10 work in this repository](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10).
The reversible history and clock ideas are credited in the
[provenance record](../../formalization.yaml).
