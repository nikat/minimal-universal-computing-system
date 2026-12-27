# Eight symbols suffice for universal 2-tag evaluation with natural halting

Research draft for independent review, 26 December 2026.

- [English manuscript, 14 pages](v1/Tag8.pdf) and [LaTeX source](v1/main.tex)
- [Reproduction guide](../../experiments/tag8/README.md) and [описание на русском](../../experiments/tag8/README.ru.md)
- [Local Lean statements and proof scripts](../../lean/Tag8/Cells.lean), uncompiled

The proposed evaluator uses two copies of each register. Guard hits have matching delays to the end of the clock. A trigger at the front changes the lane on the final sweep, erasing the clock. The terminal queue is the singleton `b`.

Sections 1–11 give the construction and mathematical argument. Section 12 reports finite checks. Section 13 proves that the local clock and data identities force an eight-dimensional production matrix, even without a postulated chain of mortal symbols. This lower bound applies to the specified architecture. The unrestricted minimum remains open.

The work is AI-assisted. There is no claim of independent proof review or full formal verification. To rebuild, run `pdflatex -halt-on-error main.tex` twice in `v1` and rename `main.pdf` to `Tag8.pdf`.
