# Universal function evaluation with natural halting

**Nikita Miropolskiy** · [All publications](../README.md) · [Verification instructions](../../lean/README.md#reproduce)

An ordinary 2-tag system deletes the first two letters of its queue and appends the production of the first. With fewer than two letters it stops. These constructions encode the program and input in the initial queue. A fixed decoder sees only the current word.

The simulation proves correct reports followed by a singleton halt on terminating inputs and silence at every step of a divergent run. The [first-report theorem](../../lean/Tag10/Evaluation.lean) applies to a graph realized by a fixed two-input counter machine. The classical existence of a universal interpreter for counter machines is external to Lean.

## Version history

| Property | v1 · Tag13 | v2 · Tag10 |
| --- | --- | --- |
| Manuscript | [Published preprint](https://hexagonmath.org/2612.08563v1) | [PDF](v2/Tag10.pdf) · [LaTeX](v2/main.tex) |
| Production table | [13 letters](../../lean/Tag13/Basic.lean) | [10 letters](../../lean/Tag10/Cells.lean) |
| Reports on a terminating run | All agree | Exactly one |
| Clock | Multiple tracks | One periodic stream with shifted outputs |
| Simulation | [Tag13.universal](../../lean/Tag13/Machine.lean) | [Tag10.universal](../../lean/Tag10/Machine.lean) |
| First report | [Tag13.evaluation](../../lean/Tag13/Evaluation.lean) | [Tag10.evaluation](../../lean/Tag10/Evaluation.lean) |

Trevor Cappallo gave a [15-symbol system](https://hexagonmath.org/2612.00127v2) under the same output convention. Lancelot de Ferrière's [six-symbol construction](https://github.com/wraitii/tag-systems) detects exact repetition of a queue. The alphabet sizes above are upper bounds for natural halting.

## Version 1

**A 13-symbol 2-tag system for universal function evaluation with natural halting**

26 December 2026 · [Hexagon 2612.08563v1](https://hexagonmath.org/2612.08563v1) · [PDF](v1/Tag13.pdf) · [LaTeX](v1/main.tex)

The [original repository snapshot](https://github.com/nikat/minimal-universal-computing-system/tree/42fea65df62273d12778d8c598778aedc6234ddb) contains the published manuscript and the preprint link. The PDF cites the [Lean sources at 0808285742af](https://github.com/nikat/minimal-universal-computing-system/tree/0808285742af381fbeb5801b26ba3aab377c4de7/lean). The archived PDF and source retain their original contents.

To rebuild from the repository root with pdfLaTeX, run

```sh
cd papers/natural-halting/v1
mkdir -p build
pdflatex -halt-on-error -output-directory=build main.tex
pdflatex -halt-on-error -output-directory=build main.tex
```

The output is `build/main.pdf`. The [Tag13 examples](../../lean/README.md#examples-and-limits) give the two reference runs.

## Version 2

**A 10-symbol 2-tag system for universal function evaluation with natural halting**

26 December 2026 · GitHub · [PDF](v2/Tag10.pdf) · [LaTeX](v2/main.tex) · [Proof revision 489a3de1283c](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10)

The ten-symbol construction gives exactly one correct report before natural halting. Sections 9–13 prove matching lower bounds for two restricted classes of constructions. The [earlier research draft](../tag10/README.md) predates the complete simulation proof.

The intermediate construction Tag12 stores each clock bit across two cells and omits the letter `v`. The [mathematical argument](../../experiments/tag12/proof.md) and [Lean proof](../../lean/Tag12/README.md) cover direct inputs and shorter packed inputs. The [Python checks](../../experiments/tag12/README.md#reproduce) compare the two formats.

[Version 2 materials](v2/README.md)
