# Nine symbols suffice for universal 2-tag evaluation with natural halting

**Research draft · 26 December 2026** · [PDF](v1/Tag9.pdf) · [LaTeX](v1/main.tex) · [Code and checks](../../experiments/tag9/README.md) · [По-русски](../../experiments/tag9/README.ru.md)

The proposed nine-letter construction combines a three-sweep clock with a two-sweep data block. A reversible packing procedure prepares the final halving phase. Theorem 1 asserts exactly one correct report from a single queue word followed by natural halting at b, and silence on infinite computations.

Section 10 gives a lower bound for a restricted family and analyses one eight-letter alternative. The unrestricted minimum remains open.

The argument is available for independent review. The [Lean source](../../lean/Tag9/Cells.lean) concerns finite local identities only and has not been compiled here. The [Tag10 formalisation](../../lean/Tag10/README.md) covers the earlier table.

Build with two runs of pdflatex -halt-on-error main.tex in [v1](v1). The resulting main.pdf is archived here as Tag9.pdf.
