# Minimal Universal Computing Systems

*Developed with GPT 6.3 Astra*

Research by **Nikita Miropolskiy** on small universal machines, with executable examples and formal proofs in Lean.

[Publications](papers/README.md) · [Lean verification](lean/README.md) · [Tag10 experiments](experiments/tag10/README.md) · [Русское описание](experiments/tag10/README.ru.md)

## Tag10 · ten symbols and one report

[A 10-symbol 2-tag system for universal function evaluation with natural halting](papers/natural-halting/v2/README.md) improves [Cappallo's upper bound](https://hexagonmath.org/2612.00127v2) from 15 symbols to 10. One periodic bit stream controls all counters. On a terminating run the decoder reads the answer from the current word exactly once. The queue then halts at a single `e`. On a divergent run the decoder stays silent forever.

[Read the paper](papers/natural-halting/v2/Tag10.pdf) · [LaTeX](papers/natural-halting/v2/main.tex) · [Lean proof](lean/Tag10/README.md) · [Reproduce the examples](experiments/tag10/README.md)

Lean verifies the complete simulation of standard deterministic counter machines. The paper also proves that ten symbols are necessary for two restricted classes of three-sweep constructions. The unrestricted minimum remains open.

## Publications

### [Universal function evaluation with natural halting](papers/natural-halting/README.md)

How small can a fixed alphabet be if an ordinary 2-tag system must compute an arbitrary partial function, report the answer from a single word and then halt by running out of pairs?

| Version | Status | Alphabet | Materials | Lean 4.19.0 |
| --- | --- | ---: | --- | --- |
| [v2](papers/natural-halting/v2/README.md) | GitHub · 26 December 2026 | 10 | [PDF](papers/natural-halting/v2/Tag10.pdf) · [LaTeX](papers/natural-halting/v2/main.tex) | Verified · [Tag10](lean/Tag10/README.md) |
| [v1](papers/natural-halting/README.md#version-1) | [Hexagon 2612.08563v1](https://hexagonmath.org/2612.08563v1) · 26 December 2026 | 13 | [PDF](papers/natural-halting/v1/Tag13.pdf) · [LaTeX](papers/natural-halting/v1/main.tex) | Verified · [Tag13](lean/README.md#the-tag13-model) |

The [first version](papers/natural-halting/v1/Tag13.pdf) used 13 symbols. [Tag12](lean/Tag12/README.md) is an intermediate construction with paired clocks and a six-command zero test. Both permit multiple agreeing reports. The [Tag10 proof guide](lean/Tag10/README.md) explains the stronger output guarantee and how the classical universality of register machines enters the argument.

## Reproduce the results

For two Tag10 examples, run the literal queue simulator from the repository root with Python 3.10 or newer.

```sh
python3 experiments/tag10/verify.py --literal return1 plus
```

### Standalone Tag10 proof for Palomar

The [`palomar-tag10` branch](https://github.com/nikat/minimal-universal-computing-system/tree/palomar-tag10) contains a self-contained Lean 4.37.1 project with a [statement](https://github.com/nikat/minimal-universal-computing-system/blob/palomar-tag10/Challenge.lean) and [proof](https://github.com/nikat/minimal-universal-computing-system/blob/palomar-tag10/Solution.lean) for Comparator. It proves the counter-machine simulation with a local implementation of the reversible reduction. The paper's lower bounds and the classical universality of counter machines are outside this formalization.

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

## License

© 2026 Nikita Miropolskiy. The original papers, Lean proofs, code, examples and documentation in this repository are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE).

External dependencies retain their own terms. In particular, [`lean/verify.py`](lean/verify.py) downloads two [upstream Lean files](lean/README.md#provenance) separately.
