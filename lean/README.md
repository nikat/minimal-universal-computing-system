# Lean verification

[Tag7 proof guide](Tag7/README.md) · [Tag8 proof guide](Tag8/README.md) · [Tag9 proof guide](Tag9/README.md) · [Tag10 proof guide](Tag10/README.md) · [Main theorems](../Solution.lean) · [Project overview](../README.md)

## Reproduce

The current project starts at the repository root. Install [elan](https://lean-lang.org/install/) and run

```sh
lake build
```

Lake selects [Lean 4.37.1](../lean-toolchain) and builds the following modules without external packages.

| Module | Purpose |
| --- | --- |
| [Challenge](../Challenge.lean) | Independent statements for the four systems, with six theorems and one encoder left to supply |
| [Tag7](Tag7.lean) | A seven-symbol evaluator with one shared helper, a unique report and natural halting |
| [Tag8](Tag8.lean) | A paired clock, a fixed decoder, universal evaluation and a restricted lower bound |
| [Tag9](Tag9.lean) | Compilation of partial recursive functions, reversible simulation, unique report and natural halt |
| [Tag10](Tag10.lean) | Proof library, from the ten rules to reversible machine simulation |
| [Solution](../Solution.lean) | End-to-end results for all four systems and axiom reports |
| [Examples](Examples.lean) | [Tag7 short templates](Examples/Tag7.lean), [Tag8 minimization and arity zero](Examples/Tag8.lean), [Tag9 addition and unbounded search](Examples/Tag9.lean) alongside Tag10 immediate halting, increment and an infinite loop |

For Tag7 and the [version 4 paper](../papers/natural-halting/v4/README.md), run `lake build Tag7 Examples.Tag7 Examples.SevenTimes Examples.SevenChecks`. After building, run

```sh
lake env leanchecker --verbose --fresh Tag7
lake env leanchecker --verbose --fresh Examples.SevenTimes
lake env leanchecker --verbose --fresh Examples.SevenChecks
python3 scripts/check_tag7.py --lean
```

The three kernel replays cover the general theorem, [exact reporting
and halting times](Examples/SevenTimes.lean) and the [supplementary
table](Examples/SevenChecks.lean). The archived paper revision contains
the first two modules. The [supplement](../papers/natural-halting/v4/Checkpoints.pdf)
adds the third. The Python command compares all
seven productions, builds [four queues](../experiments/tag7/README.md)
and checks their complete runs in Lean and Python. The kernel also checks
[the literal run of `one`](Tag7/Compact.lean) and proves the two outcomes
of the short templates for [all inputs](Examples/SevenFinish.lean).
The general theorem is [`Tag7.seven_symbols`](Tag7.lean#L27).

Run `python3 scripts/check_tag8.py --compact --lean` after building. It
compares the [seven short words](../experiments/tag8/README.md#compact-clocks)
against Python. The [examples](Examples/Tag8.lean) include a kernel-checked
report at step 6,529 and halt at step 10,014. The [four templates](Examples/Compact.lean)
also have proofs for unbounded inputs. To reproduce the seven archived
words and the original trace of `one`, omit `--compact`. See the
[proof guide](Tag8/README.md) for the details.

Run `python3 scripts/check_tag9_seeds.py` after building to compare the nine
gate-level inputs from [the reference set](../experiments/tag9/examples)
with the [Lean encoder](Examples/Seeds.lean). This check uses only Python's
standard library and the current Lean project. It replays `one` and `zero`.
For all seven complete [Tag9 traces](../experiments/tag9/README.md), run

```sh
python3 scripts/check_tag9_seeds.py --extended
```

The remaining inputs `twice` and `loop` have [separate C++ runs](../experiments/tag9/README.md).
The latter is a finite prefix.

On Linux, install Python 3 and bubblewrap with unprivileged user namespaces available. Then run

```sh
python3 scripts/check_comparator.py
```

The script copies the project sources into a fresh directory, adds the toolchain's NanoDa and con-ron checkers to a temporary configuration and runs Lake Comparator. [The submitted configuration](../comparator.json) names only the declarations and the three permitted axioms. The proof imports no Challenge declarations. Only the Challenge contains deliberate placeholders.

For [Palomar](https://submit.palomar-registry.org/), select the full SHA of the version being reviewed. The Lake project, [metadata](../formalization.yaml) and Comparator configuration are at the repository root.

## Earlier proofs and the paper's examples

[Version 2](../papers/natural-halting/v2/README.md) cites [the Lean 4.19.0 sources at 489a3de1283c](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean). The older project predates the module system used by Palomar. It remains reproducible at that immutable revision.

| Construction | Simulation | Two-input evaluation |
| --- | --- | --- |
| [Tag10](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10) | [Tag10.universal](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10/Machine.lean) | [Tag10.evaluation](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10/Evaluation.lean) |
| [Tag12](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag12) | [Tag12.universal](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag12/Machine.lean) | [Tag12.evaluation](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag12/Evaluation.lean) |
| [Tag13](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag13) | [Tag13.universal](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag13/Machine.lean) | [Tag13.evaluation](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag13/Evaluation.lean) |

From the repository root with Git, elan and Python 3.10 or newer, run

```sh
python3 lean/verify.py --smoke
```

[The verifier](verify.py) restores the cited project from Git into `.lake/legacy/lean`. It fetches the pinned commit separately if needed, without switching branches. It builds all three proofs, replays their declarations and checks seven Tag10 inputs, four Tag12 inputs and two Tag13 inputs. Omit `--smoke` to skip the examples. Use `--deps-only` to prepare just the sources. The first run needs network access.

## Provenance

The original verifier fetches `SixSymbol.lean` and `ReversibleCounter.lean` from [Lancelot de Ferrière's pinned revision](https://github.com/wraitii/tag-systems/tree/036871664d88f11c25dac57dd04065dcdbe771f2/lean) and checks both SHA-256 digests. [Tag7](Tag7/README.md), [Tag8](Tag8/README.md), [Tag9](Tag9/README.md) and [Tag10](Tag10/README.md) implement the machine reductions locally. Tag10's compiled initial words can differ from the earlier encoder's output.
