# A 10-symbol 2-tag system for universal function evaluation with natural halting

**Nikita Miropolskiy** · Version 2 · 26 December 2026

[PDF](Tag10.pdf) · [LaTeX](main.tex) · [Lean proof](../../../lean/Tag10/README.md) · [Examples](../../../experiments/tag10/README.md) · [Version history](../README.md)

This revision improves [Cappallo's upper bound](https://hexagonmath.org/2612.00127v2) from 15 symbols to 10 for ordinary 2-tag systems with single-word output and natural halting. The [first version](../v1/Tag13.pdf) used 13 symbols. An [intermediate construction](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag12/README.md) used 12.

One periodic bit stream now controls all counters. On every terminating computation the decoder reads the answer from exactly one queue, then the system halts at the single letter `e`. On a divergent computation the decoder stays silent forever.

## Scope of the proofs

The [current Lean 4.37.1 statement](../../../Challenge.lean) and [solution](../../../Solution.lean) give a self-contained proof of the simulation. The project builds at the repository root with `lake build`. See the [verification guide](../../../lean/README.md) for Comparator and the three kernel checks.

Section 8 links to [Lean revision 489a3de1283c](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10). The reduction is verified for standard deterministic counter machines. The existence of a universal counter-machine interpreter is a classical result used in the text.

- [Tag10.universal](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10/Machine.lean#L163) proves the simulation, including the unique report, subsequent halt and silent divergence.
- [Tag10.evaluation](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10/Evaluation.lean#L45) transfers any graph realized by a fixed two-input machine.

Sections 9–13 give mathematical proofs that ten letters are necessary for two restricted classes of three-sweep constructions. The unrestricted minimum remains open.

## Reproduce

To build the paper from the repository root with pdfLaTeX, run

```sh
cd papers/natural-halting/v2
mkdir -p build
pdflatex -no-shell-escape -halt-on-error -output-directory=build main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=build main.tex
```

The result is `build/main.pdf`. To reproduce the original proof and example inputs cited in section 8, run `python3 lean/verify.py --smoke` from the repository root with Lean 4.19.0 and Python 3.10 or newer. See [earlier proofs](../../../lean/README.md#earlier-proofs-and-the-papers-examples) for details.
