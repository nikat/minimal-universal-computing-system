# Tag12 in Lean 4.19.0

[The twelve rules](Basic.lean) · [Literal step](Trace.lean) · [Decoder](Read.lean) · [Main theorem](Machine.lean) · [First report](Evaluation.lean) · [Mathematical argument](../../experiments/tag12/proof.md)

## Result

Let `m` be a standard deterministic counter machine, `input` its register file,
`o` its output register, and `std : ReversibleCounter.Standard m`.
For either value of `short`, set `w := Tag12.encode m input o std short`.
The theorem `Tag12.universal m input o std short` gives

```lean
(∀ v, Tag12.Returns w v ↔ Tag12.Outputs m input o v) ∧
(Tag12.Diverges w ↔ ¬Tag12.Halts m input)
```

A successful run reports the source result before reaching the singleton
`[e]`. Every report agrees, and the singleton has no successor. On divergence
there is a queue at every natural time and the decoder always returns `none`.
[Execution.lean](Execution.lean) defines these conditions using individual
pair deletions. The decoder sees only the current word.

[Evaluation.lean](Evaluation.lean) proves that the first report is correct
and every earlier observation is silent. Its hypothesis is a graph realized
by a fixed standard counter machine with two input registers. As in the
[Tag13 development](../README.md), the existence of a universal register
interpreter is an external computability result. The construction gives an
upper bound of 12 symbols for this convention. Minimality remains open.

## Check the proof

Install [elan](https://lean-lang.org/install/) and Python 3.10 or later.
From the repository root run

```sh
python3 lean/verify.py --smoke
```

This checks the two pinned dependency digests, builds both developments,
and replays all safe declarations in the Lean kernel. The replay requires
`universal` and `evaluation` in both namespaces and rejects new axioms and
uses of `sorryAx`. Omit `--smoke` to skip the Python cross-checks.

To inspect Tag12 alone, run the following from the repository root.

```sh
cd lean
python3 verify.py --deps-only
lake build Tag12.All
python3 ../experiments/tag12/check_lean.py
```

[All.lean](All.lean) prints the statement and axiom dependencies. Both main
theorems use `propext`, `Classical.choice` and `Quot.sound`. The executable
encoder uses `propext` and `Quot.sound`, and the decoder uses `propext`.

## Proof guide

| Module | What to inspect |
| --- | --- |
| [Basic](Basic.lean) | `alphabet_size` proves the list has 12 distinct letters and covers `Sym`. The local identities evaluate the actual productions. |
| [Blocks](Blocks.lean), [Layout](Layout.lean) | `dial_step` applies the same XOR correction to both faces. Each erased face adds one extra `e`, so `dial_ghost` preserves parity across a pair. `Fits.live` and `Fits.wipe` compose clocks and counters. |
| [Trace](Trace.lean), [Physical](Physical.lean) | `pending` accounts for the odd final letter consuming a new partner. `physical` proves silence during live sweeps. During erasure `no_data` handles the case where the old word no longer ends in a `t`. |
| [Rows](Rows.lean), [Guard](Guard.lean) | `guard_prog` proves both branches of the six-command test for all register values. A register holding zero has one tile. |
| [Code](Code.lean), [Period](Period.lean) | Each gate takes 32 commands. The final test and continuation take 44. Padding gives a power-of-two period. |
| [Read](Read.lean), [Lap](Lap.lean) | The first two closed groups must contain 128 and 2^(4r+3) copies of `a`. A passive output exponent stays within three of its intended multiple of four. `last_command` proves the final report and cleanup. |
| [Seed](Seed.lean) | `depth_ok`, `depth_min` and `boot` justify clock trimming and the silent unpacking sweep. |
| [Machine](Machine.lean), [Examples](Examples.lean) | Transfer from reversible to standard machines, including immediate halt, increment, countdown and an infinite loop. |

## Direct and short inputs

The default `short := false` uses a full period of clock pairs and removes
the first virtual letter. With `short := true` the encoder computes the least
vanishing difference order for each clock. The first three clocks keep at
least one pair for the front and the two count separators. Preimages
`G`, `H`, `z` and `t` are separated by `e`. An ordinary sweep restores
the cut while the last `t` keeps the decoder silent. The table and decoder
are identical for both inputs.

[Smoke12.lean](../Smoke12.lean) emits the four [example words](../../experiments/tag12/README.md#reproduce).
Identity uses the full standard-machine encoder. Increment uses the reversible
entry point directly, with reversibility proved in [Examples.lean](Examples.lean).
The [cross-check](../../experiments/tag12/check_lean.py) requires exact agreement with
Python, then checks the report times, values and halt by literal simulation.
The Lean theorem concerns the Lean encoder. Python is independently tested.

The proof adapts the [Tag13 modules](../Tag13) and imports the same pinned
[upstream sources](../README.md#provenance) for finite differences, table
lookup, reversible gates and history. No Tag13 module is imported by Tag12.
