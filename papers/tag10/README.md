# Ten symbols suffice for universal 2-tag evaluation with natural halting

**Archived research draft · 26 December 2026** · [PDF](v1/Tag10.pdf) · [LaTeX source](v1/main.tex) · [All publications](../README.md)

Tag10 uses ten fixed productions. The manuscript gives an encoder for register machines and a decoder that sees only the current queue. Its claim is that a terminating computation reports once, then halts at the single letter `e`. A divergent computation runs forever in silence.

A failed decrement changes the alignment of the third sweep. This leaves the clock cells synchronized on the second sweep. Placing counters at selected distances lets one clock produce different shifts of the same program. Two destructive commands clear the queue after readout.

## Scope and verification

Theorem 1 gives the mathematical argument for universality. Theorem 7 proves a lower bound of ten under explicit matrix identities. Whether any other architecture works with fewer symbols remains open.

- [Python implementation and instructions](../../experiments/tag10/README.md) · [Описание по-русски](../../experiments/tag10/README.ru.md)
- [Example queues](../../experiments/tag10/examples) · [Reference runs](../../experiments/tag10/checks.txt) · [Cross-check](../../experiments/tag10/crosscheck.txt)
- [Experiment revision cited in the manuscript](https://github.com/nikat/minimal-universal-computing-system/tree/3deba33d590c46110f231bbc593772c3140d8de8/experiments/tag10)
- The [complete Tag10 simulation proof](../../lean/Tag10/README.md) was checked after this draft. The archived manuscript retains its original verification status. The lower bound remains a mathematical argument.

For the revised argument and links to the full Lean development, see [version 2 of the natural halting paper](../natural-halting/v2/README.md).

## Build the manuscript

From the repository root, run

```sh
cd papers/tag10/v1
mkdir -p build
pdflatex -halt-on-error -output-directory=build main.tex
pdflatex -halt-on-error -output-directory=build main.tex
```

The resulting file is `build/main.pdf`. The archived copy is [Tag10.pdf](v1/Tag10.pdf).
