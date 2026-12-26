# Tag10 · one report, then natural halting

[Table](Cells.lean) · [Main theorem](Machine.lean) · [Evaluation](Evaluation.lean) · [Python examples](../../experiments/tag10/README.md) · [Paper · v2](../../papers/natural-halting/v2/Tag10.pdf)

A step of this ordinary 2-tag system removes two letters and appends the production of the first. A word of length zero or one has no successor. The ten productions and the decoder are fixed. Only the initial word depends on the source machine, its input and its designated output register.

## What Lean proves

For every standard deterministic counter machine, register file and output register, [`Tag10.universal`](Machine.lean) proves two equivalences.

- The source halts with value `v` in the output register if and only if the encoded word satisfies `Returns w v`.
- The source never halts if and only if the encoded word satisfies `Diverges w`.

[Returns](Execution.lean) requires a report at exactly one step `a`. At a later step `b` the word is precisely `[e]`, with no successor. Every other reachable word, including the final singleton, is silent. [Diverges](Execution.lean) requires a word and a silent decoder at every natural step index. The time index is an argument of the run function. The [decoder](Trace.lean) receives just the current word.

[`Tag10.evaluation`](Evaluation.lean) transfers any graph realized by a fixed standard machine with two numerical inputs. Choose distinct registers for program and argument. The classical existence of a universal counter-machine interpreter is external to this development, as for Tag12 and Tag13. No lower bound on alphabet size is assumed or proved here.

## Following the proof

| Step | Modules |
| --- | --- |
| Check the local projections and turn them into literal pair deletions, including odd boundaries | [Cells](Cells.lean), [Trace](Trace.lean), [Blocks](Blocks.lean) |
| Track live words, the report and the two erasure commands | [Layout](Layout.lean), [Erase](Erase.lean) |
| Separate the shifted prescriptions on one periodic stream | [Position](Position.lean), [Signal](Signal.lean) |
| Follow each track, implement gated changes and compose a period | [Run](Run.lean), [Gate](Gate.lean), [Round](Round.lean) |
| Prove the unique report and the halt, and construct the initial clock bits | [Final](Final.lean), [Seed](Seed.lean), [Compile](Compile.lean) |
| Recover every physical time step and compile standard machines through the reversible simulation | [Execution](Execution.lean), [Machine](Machine.lean) |
| Transfer the graph and check concrete source machines | [Evaluation](Evaluation.lean), [Examples](Examples.lean) |

The machine proof adapts the [Tag12 reduction](../Tag12/Machine.lean). Both use the same [pinned sources](../README.md#provenance) for the register machines, reversible simulation and gate lists. The Tag10 queue proof uses its own ten productions throughout.

## Reproduce

With Lean 4.19.0 via elan and Python 3.10 or newer, run from the repository root with assertions enabled.

```sh
python3 lean/verify.py --smoke
```

This checks both upstream digests, builds all three developments and [replays the declarations](../Replay.lean) in the Lean kernel. [All.lean](All.lean) prints the axiom dependencies. The two main theorems use only `propext`, `Classical.choice` and `Quot.sound`. Omit `--smoke` to run just the formal checks.

The [Lean examples](Examples.lean) include increment and divergence for arbitrary natural inputs. Separately, [Smoke10.lean](../Smoke10.lean) emits seven small gate-level inputs. [check_lean.py](../../experiments/tag10/check_lean.py) compares them letter by letter with both Python encoders and the saved inputs, then runs the test cases. It uses literal steps for `return1` and sweep checks for the others. The finite prefix of `loop` only tests the simulator. To run literal steps on all seven examples use `python3 experiments/tag10/verify.py --literal`.
