# Publications

Each work has a page linking its manuscript versions to the corresponding proofs and experiments.

| Work | First version | Latest revision on GitHub |
| --- | --- | --- |
| [Universal function evaluation with natural halting](natural-halting/README.md) | [v1 · 13 symbols](natural-halting/v1/Tag13.pdf) · [Hexagon](https://hexagonmath.org/2612.08563v1) | [v2 · 10 symbols](natural-halting/v2/README.md) · [PDF](natural-halting/v2/Tag10.pdf) · [LaTeX](natural-halting/v2/main.tex) |

## Archived research drafts

[Ten symbols suffice for universal 2-tag evaluation with natural halting](tag10/README.md) · [PDF](tag10/v1/Tag10.pdf) · [Experiments](../experiments/tag10/README.md)

The [second version of the natural halting paper](natural-halting/v2/README.md) supersedes this draft. The draft predates the [complete Lean verification of the simulation](../lean/Tag10/README.md). [Tag12](../lean/Tag12/README.md) is an intermediate construction.

## Repository conventions

- Give each work a stable directory under `papers/`. Keep revisions of the same work in `v1/`, `v2/` and so on, with the original PDF and LaTeX source for each published version.
- Record the preprint identifier, date and exact proof revision on the work's page. Use relative links for navigation inside the repository.
- Keep reusable proofs in [lean](../lean/README.md) and programs in [experiments](../experiments). Before building a new manuscript, check the code and use its full Git commit hash in the manuscript's proof links.
- Tag a published snapshot as `<work>-v<number>`. Keep draft versions visibly marked until publication.

[Project overview](../README.md)
