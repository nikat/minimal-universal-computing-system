# Minimal universal computing system

**A 13-symbol 2-tag system for universal function evaluation with natural halting**

Nikita Miropolskiy · [Hexagon preprint 2612.08563v1](https://hexagonmath.org/2612.08563v1) · 26 December 2026

[Read the paper (PDF)](paper/Tag13.pdf) · [LaTeX source](paper/main.tex) · [Lean proof and instructions](lean/README.md) · [Main theorem](lean/Tag13/Machine.lean) · [First report](lean/Tag13/Evaluation.lean)

## The problem

How small can a fixed alphabet be if an ordinary 2-tag system must compute arbitrary partial functions, let a decoder read the answer from one word, and then halt by running out of pairs?

Trevor Cappallo gave a [15-symbol construction](https://hexagonmath.org/2612.00127v2). The Tag13 preprint gives an upper bound of **13 symbols** under the same output convention. The construction does not establish minimality. The [six-symbol system by Lancelot de Ferrière](https://github.com/wraitii/tag-systems) uses a different stopping criterion, exact repetition of a queue.

## Tag12 follow-up

The [12-symbol construction](tag12/README.md) removes `v` by storing the clock mask across a pair of cells. It includes a [mathematical argument](tag12/proof.md), an [encoder and simulator](tag12/tag12.py) and [reproducible checks](tag12/verify.py). Run `python3 tag12/verify.py --short --literal id1 inc` from the repository root.

Lean 4.19.0 checks the 12-symbol construction end to end. [`Tag12.universal`](lean/Tag12/Machine.lean) covers standard deterministic counter machines and [`Tag12.evaluation`](lean/Tag12/Evaluation.lean) gives the first-report theorem. Both cover direct and shortened, packed inputs. See the [proof guide](lean/Tag12/README.md) for the alphabet, step function, decoder and verification commands.

The paper and the table below describe **Tag13**. The [Tag12 table](tag12/README.md#the-table) and decoder thresholds are different. The minimum alphabet size remains open.

## All thirteen rules

Given a word `αβw`, delete its first two letters and append the production of `α` to `w`. A word of length zero or one has no successor. Letter case matters. The symbol `e` is a letter and `ε` is the empty word.

| Role | Productions |
| --- | --- |
| Erasure and delay | `e → ε` · `z → e` · `y → z` · `v → yyyy` |
| Clock (`D`) | `D → dzdd` · `d → G` · `G → DDev` |
| Clock (`I`) | `I → izii` · `i → H` · `H → evII` |
| Counter | `a → b` · `b → t` · `t → aayzaaaeaeyeaeae` |

The letters and productions match [`Tag13.Sym` and `Tag13.prod`](lean/Tag13/Basic.lean). For example, `aaz → zb → e`. On the second step the last original letter `z` pairs with the newly appended `b`.

Programs and data are encoded in the initial word. Three sweeps implement a command. The last counter selects a pattern that erases the other counters and the clock cores, leaving an odd number of copies of `e`. These disappear in pairs until a single `e` remains.

## What Lean checks for Tag13

The theorem [`Tag13.universal`](lean/Tag13/Machine.lean) covers every standard deterministic counter machine, input file and output register. If the source halts, a fixed decoder reports the correct value before the queue halts at `e`. Every report agrees. If the source runs forever, the queue runs forever and the decoder stays silent at every step.

[`Tag13.evaluation`](lean/Tag13/Evaluation.lean) gives the corresponding first-report statement for a graph realized by a fixed two-input counter machine. The classical theorem that counter machines can implement a universal interpreter is used outside Lean. See the paper, sections 7 and 8.

## Reproduce

Install [elan](https://lean-lang.org/install/) and Python 3.10 or newer, then run from the repository root

```sh
cd lean
python3 verify.py --smoke
```

This selects Lean 4.19.0, obtains two pinned upstream files, verifies their SHA-256 digests, builds both proofs, replays the safe declarations in Lean's kernel, and runs separate Python simulations. Omit `--smoke` to skip the simulations. No Mathlib is required.

The Tag13 simulation results are below. The [four Tag12 runs](tag12/README.md#reproduce) also compare the initial words from Lean and Python letter for letter.

| Run | Initial length | First report | Steps until halt | Final word |
| --- | ---: | ---: | ---: | --- |
| Return 1 immediately | 14,002 | 169,942 | 1,664,708 | `e` |
| Increment 0, reversible input | 43,164 | 18,699,503 | 23,085,482 | `e` |

The two rows use different encoder entry points as explained in [the verification notes](lean/README.md). The executable examples are small because the representation grows exponentially with register values.

## Build the paper

From the repository root run

```sh
cd paper
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

This produces `main.pdf`. The checked-in copy is named `Tag13.pdf`. The source contains its own bibliography.

## Credits and verification scope

The clock method, conditional updates and reversible reduction build on [UT6](https://esolangs.org/wiki/UT6). The Lean project uses the unmodified sources [SixSymbol.lean and ReversibleCounter.lean](https://github.com/wraitii/tag-systems/tree/036871664d88f11c25dac57dd04065dcdbe771f2/lean). The 13-symbol proof develops the three sweeps, controlled erasure, single-word decoder and simulation through individual tag steps. OpenAI ChatGPT developed the construction, manuscript, new Lean code and tests under the contributor's direction.

[Verified version of the Lean project](https://github.com/nikat/minimal-universal-computing-system/tree/0808285742af381fbeb5801b26ba3aab377c4de7/lean)
