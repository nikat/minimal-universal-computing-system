# Lean verification

[Paper v2](../papers/natural-halting/v2/Tag10.pdf) · [Tag10 proof guide](Tag10/README.md) · [Main theorem](../Solution.lean) · [Project overview](../README.md)

## Reproduce

The current project starts at the repository root. Install [elan](https://lean-lang.org/install/) and run

```sh
lake build
```

Lake selects [Lean 4.37.1](../lean-toolchain) and builds the following modules without external packages.

| Module | Purpose |
| --- | --- |
| [Challenge](../Challenge.lean) | Independent definitions of the table, decoder and machine semantics, with the two theorems and one encoder left to supply |
| [Tag10](Tag10.lean) | Proof library, from the ten rules to reversible machine simulation |
| [Solution](../Solution.lean) | The total encoder and end-to-end simulation theorem, with axiom reports |
| [Examples](Examples.lean) | Immediate halting, increment and an infinite loop for arbitrary initial values |

On Linux, install Python 3 and bubblewrap with unprivileged user namespaces available. Then run

```sh
python3 scripts/check_comparator.py
```

The script copies the project sources into a fresh directory, adds the toolchain's NanoDa and con-ron checkers to a temporary configuration and runs Lake Comparator. [The submitted configuration](../comparator.json) names only the declarations and the three permitted axioms. The proof imports no Challenge declarations. Only the Challenge contains deliberate placeholders.

For [Palomar](https://submit.palomar-registry.org/), select the full SHA of the version being reviewed. The Lake project, [metadata](../formalization.yaml) and Comparator configuration are at the repository root.

## Earlier proofs and the paper's examples

The paper cites [the Lean 4.19.0 sources at 489a3de1283c](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean). The older project predates the module system used by Palomar. It remains reproducible at that immutable revision.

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

The original verifier fetches `SixSymbol.lean` and `ReversibleCounter.lean` from [Lancelot de Ferrière's pinned revision](https://github.com/wraitii/tag-systems/tree/036871664d88f11c25dac57dd04065dcdbe771f2/lean) and checks both SHA-256 digests. The current [Tag10 development](Tag10/README.md) implements the machine reduction locally. Its compiled initial words can differ from the earlier encoder's output.
