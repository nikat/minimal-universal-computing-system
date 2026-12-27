# Publications

Each work has a page linking its manuscript versions to the corresponding proofs and experiments.

| Work | First version | Latest preprint |
| --- | --- | --- |
| [Universal function evaluation with natural halting](natural-halting/README.md) | [v1 · 13 symbols](natural-halting/v1/Tag13.pdf) · [Hexagon](https://hexagonmath.org/2612.08563v1) | [v4 · 7 symbols](natural-halting/v4/README.md) · [aiXiv v2](https://aixiv.online/pdf/2612.11085v2) · [Hexagon v4](https://hexagonmath.org/abs/2612.08563v4) · [PDF](natural-halting/v4/Tag7.pdf) · [LaTeX](natural-halting/v4/main.tex) · [Supplement](natural-halting/v4/Checkpoints.pdf) |

## Repository conventions

- Give each work a stable directory under `papers/`. Keep revisions of the same work in `v1/`, `v2/` and so on, with the original PDF and LaTeX source for each published version.
- Record the preprint identifier, date and exact proof revision on the work's page. Use relative links for navigation inside the repository.
- Keep reusable proofs in [lean](../lean/README.md) and programs in [experiments](../experiments). Before building a new manuscript, check the code and use its full Git commit hash in the manuscript's proof links.
- Tag a published snapshot as `<work>-v<number>`. Keep draft versions visibly marked until publication.

[Project overview](../README.md)
