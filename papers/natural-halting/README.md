# Universal function evaluation with natural halting

**Nikita Miropolskiy** · [All publications](../README.md) · [Verification instructions](../../lean/README.md#reproduce)

An ordinary 2-tag system deletes the first two letters of its queue and appends the production of the first. With fewer than two letters it stops. These constructions encode the program and input in the initial queue. A fixed decoder sees only the current word.

[Version 3](v3/README.md) proves in Lean that one eight-symbol table evaluates all partial recursive functions of finite arity. The proof constructs a finite input template for each function. For a jointly partial recursive evaluator the same template accepts every program number and argument. The proof also establishes a matching lower bound for a specified set of local clock and data equations.

## Version history

| Property | v1 · Tag13 | v2 · Tag10 | [v3 · Tag8](v3/README.md) |
| --- | --- | --- | --- |
| Manuscript | [Published preprint](https://hexagonmath.org/2612.08563v1) | [PDF](v2/Tag10.pdf) · [LaTeX](v2/main.tex) | [aiXiv:2612.11085](https://aixiv.online/abs/2612.11085) |
| Production table | [13 letters](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag13/Basic.lean) | [10 letters](../../lean/Tag10/Spec.lean) | [8 letters](../../lean/Tag8/Statement.lean#L20) |
| Reports on a terminating run | All agree | Exactly one | Exactly one |
| Clock | Multiple tracks | One periodic stream with shifted outputs | Delayed test of a second register copy |
| Simulation | [Tag13.universal](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag13/Machine.lean) | [Tag10.simulation](../../Solution.lean) | [Tag8.universal](../../lean/Tag8/Universal.lean#L26) |
| First report | [Tag13.evaluation](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag13/Evaluation.lean) | [Tag10.evaluation](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10/Evaluation.lean) | [Tag8.eight_symbols](../../Solution.lean#L65) |

Trevor Cappallo's [15-symbol system](https://hexagonmath.org/pdf/2612.00127v2#page=1) also halts by length. His Theorem 1 guarantees a correct first report and allows later reports of the same value. Versions 2 and 3 here guarantee exactly one report. Lancelot de Ferrière's [six-symbol construction](https://github.com/wraitii/tag-systems) uses a different stopping rule based on exact repetition of a queue.

## Version 3

**Eight symbols suffice for universal 2-tag evaluation with natural halting**

27 December 2026 · [aiXiv:2612.11085](https://aixiv.online/abs/2612.11085) · [PDF](v3/aixiv/paper/Tag8.pdf) · [LaTeX](v3/aixiv/paper/main.tex) · [Proof and examples](v3/README.md) · [Lean sources at 4126eb5722fe](https://github.com/nikat/minimal-universal-computing-system/tree/4126eb5722feb82735f2412656353b9eae8a3bb4/lean)

Each register has two copies at distances `4u` and `u` from the end of the clock. Delaying the second test by `3u` commands cancels the two changes in alignment at the end. On a defined input the decoder reports once, strictly before the queue halts at `b`. Every word on a divergent run is silent.

[Theorem 11](../../Solution.lean#L78) proves that the [local equations](../../lean/Tag8/Local/Statement.lean#L25) require at least eight letters, allowing arbitrary production lengths. The minimum for unrestricted natural halting remains open.

The [initial Tag8 draft](https://github.com/nikat/minimal-universal-computing-system/tree/7f617e5bd83e2cbeddd5f2865e7bf3d23722c925/papers/tag8/v1) gives the same table and decoder. Version 3 uses the general schedule formalised in Lean. Section 18 and the [experiments](../../experiments/tag8/README.md) distinguish it from the shorter schedules used for literal runs.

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

The output is `build/main.pdf`. The [Tag13 examples](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/README.md#examples-and-limits) give the two reference runs.

## Version 2

**A 10-symbol 2-tag system for universal function evaluation with natural halting**

26 December 2026 · [PDF](v2/Tag10.pdf) · [LaTeX](v2/main.tex) · [Current Lean proof](../../Solution.lean) · [Proof cited in the paper](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10)

[Version 2](v2/README.md) gives exactly one correct report before natural halting. The [two-input theorem](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10/Evaluation.lean#L45) assumes a counter machine realising the evaluation graph. Version 2 uses the classical existence of a universal interpreter outside Lean. Sections 9–13 prove matching lower bounds for two restricted classes of constructions.

## Intermediate constructions

[Tag9](../../lean/Tag9/README.md) uses a nine-letter table. Tag8 reuses its compiler for partial recursive functions, reversible history and packing. The [research draft](https://github.com/nikat/minimal-universal-computing-system/blob/1007d7eb0bf0219979a795e9113d85ab0069398e/papers/tag9/v1/Tag9.pdf) and [experiments](../../experiments/tag9/README.md) describe the intermediate design.

Tag12 stores each clock bit across two cells and omits the letter `v`. The [mathematical argument](../../experiments/tag12/proof.md) and [Lean proof](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag12/README.md) cover direct inputs and shorter packed inputs. The [Python checks](../../experiments/tag12/README.md#reproduce) compare the two formats.
