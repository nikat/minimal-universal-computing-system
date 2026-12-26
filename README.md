# Minimal Universal Computing Systems

*Developed with GPT 6.3 Astra*

Research by **Nikita Miropolskiy** on small universal machines.

[Publications](papers/README.md) · [Lean proofs](lean/README.md) · [Experiments](experiments/tag10/README.md) · [По-русски](experiments/tag10/README.ru.md)

## A 10-symbol 2-tag system for universal function evaluation with natural halting

**Version 2 · 26 December 2026** · [PDF](papers/natural-halting/v2/Tag10.pdf) · [LaTeX](papers/natural-halting/v2/main.tex) · [Version history](papers/natural-halting/README.md)

The same ten productions work for every input program. Each step removes the first two letters and appends the production of the first. If the program returns a number, a fixed decoder reads it from exactly one word. The queue later halts at the single letter `e`. If the program runs forever, the decoder stays silent.

This improves [Cappallo's upper bound](https://hexagonmath.org/2612.00127v2) from 15 letters to 10. The paper also proves that two restricted classes of three-sweep constructions require ten letters. The unrestricted minimum remains open.

| Construction | Manuscript or notes | Formal proof |
| --- | --- | --- |
| **Tag10** | [Version 2](papers/natural-halting/v2/README.md) | [Lean 4.37.1](Solution.lean) · [Proof guide](lean/Tag10/README.md) |
| Tag12 | [Intermediate construction](experiments/tag12/proof.md) | [Lean 4.19.0](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag12) |
| Tag13 | [Version 1](papers/natural-halting/v1/Tag13.pdf) · [Hexagon 2612.08563v1](https://hexagonmath.org/2612.08563v1) | [Lean 4.19.0](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag13) |

## Verify Tag10

[Statement](Challenge.lean) · [Solution](Solution.lean) · [Examples](lean/Examples.lean) · [Comparator](comparator.json) · [Palomar metadata](formalization.yaml)

Lean verifies the ten-letter alphabet and the simulation of every standard deterministic counter machine, including the unique report, subsequent halt and silent divergence. The paper uses the classical existence of a universal counter-machine interpreter. That existence result and the lower bounds lie outside the formal proof.

Install [elan](https://lean-lang.org/install/) and run the following at the repository root. The project uses only Lean 4.37.1 and its standard library.

```sh
lake build
```

The three expected `sorry` warnings mark the declarations in the independent Challenge. The solution supplies the encoder and both proofs. To compare the declarations and replay the proof with Lean, NanoDa and con-ron on Linux with bubblewrap, run

```sh
python3 scripts/check_comparator.py
```

The [verification guide](lean/README.md) explains the checks and how to reproduce the earlier Lean revision cited by the paper.

## Run the experiments

With Python 3.10 or newer, run two examples by literal pair deletion.

```sh
python3 experiments/tag10/verify.py --literal return1 plus
```

See [Tag10](experiments/tag10/README.md) for the full table, inputs and independent encoder checks, and [Tag12](experiments/tag12/README.md) for the earlier construction.

## Credits and license

The clock and reversible simulation build on [UT6](https://esolangs.org/wiki/UT6) and [Lancelot de Ferrière's work](https://github.com/wraitii/tag-systems). [Provenance](formalization.yaml) records the sources and AI assistance with the construction, manuscript, proofs and tests.

© 2026 Nikita Miropolskiy. The original papers, proofs, code, examples and documentation are licensed under [CC BY 4.0](LICENSE). The two [external Lean sources](lean/README.md#provenance) used by the historical verifier retain their own terms.
