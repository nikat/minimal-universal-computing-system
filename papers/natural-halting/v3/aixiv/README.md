# Eight symbols suffice for universal 2-tag evaluation with natural halting

**Nikita Miropolskiy** · 27 December 2026 · [aiXiv:2612.11085v1](https://aixiv.online/pdf/2612.11085v1) · [PDF](paper/Tag8.pdf) · [LaTeX](paper/main.tex) · [Proof guide](../README.md)

This is the first aiXiv deposit of [version 3](../../README.md#version-3). It gives an upper bound of eight for the [smallest universal tag system problem](https://aixiv.online/problems/smallest-universal-tag-system) with deletion number two and natural halting. The lower bound in Theorem 11 applies to the particular clock and data equations used in this construction.

The [research summary](research-summary.md) describes the search from 13 to 8 symbols. The [submission metadata](aixiv.json) records the AI declaration, authorship, license and verification commands. No session logs are included.

## Reproduce the published PDF

From the repository root, with pdfLaTeX, Latin Modern and TikZ installed, run

```sh
cd papers/natural-halting/v3
mkdir -p build/aixiv-pdf
pdflatex -no-shell-escape -halt-on-error -output-directory=build/aixiv-pdf aixiv/paper/main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=build/aixiv-pdf aixiv/paper/main.tex
cmp build/aixiv-pdf/main.pdf aixiv/paper/Tag8.pdf
```

The comparison checks byte equality on the original TeX installation. Other TeX installations may produce different PDF bytes.

## Proof revision and publication record

The preprint points to [commit `4126eb5722fe`](https://github.com/nikat/minimal-universal-computing-system/tree/4126eb5722feb82735f2412656353b9eae8a3bb4). Its Lean sources match those in the [archived draft](../Tag8.pdf). The aiXiv edition updates the abstract, references and provenance. The table, theorems, proofs and example data are unchanged.

The archive registered this version at 06:40:07 UTC on 27 December 2026. The priority record covers the LaTeX source bytes. Both files here match the public downloads byte for byte.

| File | SHA-256 |
| --- | --- |
| [LaTeX](https://aixiv.online/src/2612.11085v1) | `4200b54d3458c6dbe7e9f00ba8bc15657cf6ab475a4f73daeee544f54f2e41a1` |
| [PDF](https://aixiv.online/pdf/2612.11085v1) | `a10947b902fa2a84eedf6429f5b2a4993ecb90fd8abefcb01212970abe7727c5` |
