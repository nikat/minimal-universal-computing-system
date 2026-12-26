# Minimal Universal Computing Systems

*Developed with GPT 6.3 Astra*

Research by **Nikita Miropolskiy** on small universal machines, with executable examples and formal proofs in Lean.

[Publications](papers/README.md) · [Lean verification](lean/README.md) · [Tag12 experiments](experiments/tag12/README.md) · [Tag10 draft](papers/tag10/README.md)

## Tag10 · ten symbols and one report

[Ten symbols suffice for universal 2-tag evaluation with natural halting](papers/tag10/README.md) presents a ten-letter table and a mathematical argument for a single correct report followed by a halt at `e`. The construction uses one clock and shifts a periodic sequence to control different counters. The lower bound of ten in the draft applies to a restricted class of local rules. The unrestricted minimum remains open.

[PDF](papers/tag10/v1/Tag10.pdf) · [LaTeX](papers/tag10/v1/main.tex) · [Reproduce the examples](experiments/tag10/README.md) · [Русское описание](experiments/tag10/README.ru.md)

The [Tag10 Lean proof](lean/Tag10/README.md) now covers the complete simulation. [Tag10.universal](lean/Tag10/Machine.lean) proves exactly one report on terminating runs and silence on infinite runs. The archived research draft predates this verification.

## Publications

### [Universal function evaluation with natural halting](papers/natural-halting/README.md)

How small can a fixed alphabet be if an ordinary 2-tag system must compute an arbitrary partial function, report the answer from a single word and then halt by running out of pairs?

| Version | Status | Alphabet | Materials | Lean 4.19.0 |
| --- | --- | ---: | --- | --- |
| [v2](papers/natural-halting/v2/README.md) | In preparation | 10 | [Research draft](papers/tag10/README.md) · [Simulator](experiments/tag10/tag10.py) | Verified · [Tag10](lean/Tag10/README.md) |
| [v1](papers/natural-halting/README.md#version-1) | [Hexagon 2612.08563v1](https://hexagonmath.org/2612.08563v1) · 26 December 2026 | 13 | [PDF](papers/natural-halting/v1/Tag13.pdf) · [LaTeX](papers/natural-halting/v1/main.tex) | Verified · [Tag13](lean/README.md#the-tag13-model) |

The smallest construction verified in Lean here uses **10 symbols**. [Tag12](lean/Tag12/README.md) is an intermediate construction with paired clocks and a six-command zero test. The published first version describes the 13-symbol construction.

All three systems simulate standard deterministic counter machines. When the source halts, a decoder reads the correct result before the queue stops at a single `e`. All reports agree. If the source runs forever, the queue runs forever in silence. The [verification notes](lean/README.md#the-theorem) explain where the classical universality of register machines enters the argument.

## Reproduce the results

For two Tag10 examples, run the literal queue simulator from the repository root with Python 3.10 or newer.

```sh
python3 experiments/tag10/verify.py --literal return1 plus
```

### All three proofs

Install [elan](https://lean-lang.org/install/) and Python 3.10 or newer. From the repository root run

```sh
python3 lean/verify.py --smoke
```

This checks the two pinned upstream sources, builds Tag10, Tag12 and Tag13, replays the proofs in Lean's kernel and checks thirteen example queues. Omit `--smoke` to skip the simulations. The first run requires network access.

To run the Tag12 experiments with Python alone, use

```sh
python3 experiments/tag12/verify.py
python3 experiments/tag12/verify.py --short --literal id1 inc
```

See the [experiment guide](experiments/tag12/README.md#reproduce) for input sizes, report times and halting steps, and the [publication archive](papers/README.md) for version history and source files.

## Credits

The clock method and reversible simulation build on [UT6](https://esolangs.org/wiki/UT6) and Lancelot de Ferrière's [tag-systems](https://github.com/wraitii/tag-systems). The [provenance notes](lean/README.md#provenance) identify the upstream results and source revision. OpenAI ChatGPT assisted with the constructions, manuscript, Lean proofs and tests under the contributor's direction.
