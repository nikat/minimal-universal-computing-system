# Minimal Universal Computing Systems

This repository explores how small a universal **2-tag system** can be. A 2-tag system is a computer whose entire memory is a queue of symbols. Here you can run the machines, read the papers and check the proofs in Lean.

**Seven symbols suffice.** The smallest machine here, **Tag7**, can perform any computable calculation. Its rules stay fixed. The program and input both go into the starting queue. Size here means the number of distinct symbols, so a small machine can still need a very long queue.

[Tag7 theorem](lean/Tag7.lean#L27) · [Proof guide](lean/Tag7/README.md) · [Run Tag7](experiments/tag7/README.md) · [По-русски](experiments/tag7/README.ru.md)

[Seven symbols suffice for universal 2-tag evaluation with natural halting](papers/natural-halting/v4/README.md) · [PDF](papers/natural-halting/v4/Tag7.pdf) · [One-page supplement](papers/natural-halting/v4/Checkpoints.pdf) · [aiXiv v2](https://aixiv.online/pdf/2612.11085v2) · [Hexagon version history](https://hexagonmath.org/abs/2612.08563)

## How a 2-tag system works

Each step reads the first symbol, removes the first **two** symbols and appends the word given by the rule for the first symbol. The machine stops as soon as fewer than two symbols remain. This is **natural halting**.

Here is the entire [Tag7 rule table](lean/Tag7/Statement.lean#L20). Uppercase and lowercase letters are distinct.

| Read | Append |
| --- | --- |
| `D` | `dzz` |
| `d` | `zG` |
| `G` | `zzDDDDzzDDDeDe` |
| `a` | `b` |
| `b` | `eaeaeaeaaz` |
| `z` | `e` |
| `e` | empty word |

The word `aDeG` takes just two steps to reach a halt.

```text
aDeG  →  eGb  →  b
```

The first step removes `aD` and appends `b`. The second removes `eG` and appends nothing. Only `b` remains.

## What the proof establishes

[Tag7.seven_symbols](lean/Tag7.lean#L27) proves that Tag7 evaluates every partial recursive function of any finite number of arguments. Each function has a single template for building the starting queue. Filling in the arguments requires no execution of the program.

A **decoder** reads the answer from the current queue. It cannot change the queue or decide when to stop.

- **If the function is defined on the input**, the decoder reports it exactly once. The machine later halts at the single letter `b`.
- **If the function is undefined on the input**, the machine runs forever and the decoder stays silent.

The proof checks every step, including those between simulated instructions. [Whether the queue halts](lean/Tag7/Consequences.lean#L79) is already enough to tell whether the simulated program terminates.

Exactly once refers to **time**. In the 13-symbol example the decoder reports the same value, 1, at 30 distinct steps. [Section 2](https://aixiv.online/pdf/2612.11085v2#page=2) explains why agreement permits this and why Tag7 rules it out. [One lemma](lean/Tag7/Safety.lean#L97) excludes extra reports inside every three-sweep command, including erasure.

### Could fewer symbols work?

The [general question](https://aixiv.online/problems/smallest-universal-tag-system) remains open. For 2-tag systems with natural halting the minimum lies **between 3 and 7**. [De Mol’s decidability theorem](https://doi.org/10.3233/FI-2010-257) rules out two symbols.

The [eight-symbol lower bound](Solution.lean#L78) applies to [Tag8’s specific clock and data equations](lean/Tag8/Local/Statement.lean#L25). Tag7 changes those equations. For example, selecting even positions on each of three passes through a clock cell appends two erasers to the cell. Tag8 requires the cell to come back unchanged. [Lean checks this difference](lean/Examples/Tag7.lean#L12).

## Run the examples

From the repository root, with Python 3.10 or later, run

```sh
python3 scripts/check_tag7.py
```

The four [short examples](experiments/tag7/README.md) share the table above. The decoder is checked after every pair deletion. The fourth queue returns to its exact starting word, so it repeats forever in silence.

| Example | Starting length | Decoder | Outcome |
| --- | ---: | --- | --- |
| `one` | 1,030 | Reports 1 at step 1,906 | Halts at step 6,498 |
| `zero` | 10,630 | Reports 0 at step 16,066 | Halts at step 58,128 |
| `two` | 164,230 | Reports 2 at step 242,626 | Halts at step 884,208 |
| `loop` | 2,380 | Always silent | Returns to the start at step 168,317 |

For an example that **reports 7**, run `python3 scripts/check_tag7.py --times 126`. The input has more than $10^{154}$ letters. The command uses the [formulas proved in Lean](lean/Examples/SevenTimes.lean#L195) to compute the times without writing out the queue. The [supplement](papers/natural-halting/v4/Checkpoints.pdf) shows why only one command boundary reports.

## Check the proofs

Install [elan](https://lean-lang.org/install/) and run these commands from the repository root. The project uses [Lean 4.37.1](lean-toolchain) and its standard library.

```sh
lake build
lake env leanchecker --verbose Tag7 Tag8 Tag9 Tag10 Solution Examples
python3 scripts/check_tag7.py --lean
```

The build checks Tag7, Tag8, Tag9 and Tag10. The seven `sorry` warnings come from the independent [challenge statements](Challenge.lean). The [solution](Solution.lean) supplies the missing encoder and all six proofs.

The last command compares every production and all four initial queues in Python and Lean. Both implementations check the complete traces. The Lean kernel also checks the [exact times for `one`](lean/Tag7/Compact.lean) and proves the [halting](lean/Examples/SevenFinish.lean) and [looping](lean/Examples/SevenFrames.lean) cases for unbounded inputs.

The [verification guide](lean/README.md) covers [Comparator](comparator.json), independent proof checkers and earlier Lean versions.

## How the alphabet shrank

Each machine stores numbers in **registers** encoded by repeating blocks of symbols. A **clock** is a pattern in the queue that controls which registers change. The number in each machine's name gives its alphabet size.

| Machine | What changed | Construction | Proof |
| --- | --- | --- | --- |
| Tag13 | First version with natural halting | [Paper v1](https://hexagonmath.org/2612.08563v1) | [Lean 4.19.0](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag13) |
| Tag12 | Two clock cells share a bit | [Notes and examples](experiments/tag12/README.md) | [Lean 4.19.0](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag12) |
| Tag10 | One clock and exactly one report | [Paper v2](papers/natural-halting/v2/README.md) · [Examples](experiments/tag10/README.md) | [Lean 4.37.1](lean/Tag10/README.md) |
| Tag9 | Register updates take two passes through the queue | [Notes and examples](experiments/tag9/README.md) | [Lean 4.37.1](lean/Tag9/README.md) |
| Tag8 | Two copies of each register eliminate a delay symbol | [Paper v3](papers/natural-halting/v3/README.md) · [Examples](experiments/tag8/README.md) | [Lean 4.37.1](lean/Tag8/README.md) |
| **Tag7** | Two timed tests of a single copy and a shared helper | [Paper v4](papers/natural-halting/v4/README.md) · [Examples](experiments/tag7/README.md) | [Lean 4.37.1](lean/Tag7/README.md) |

Tag8 tests two copies of a register to cancel a shift in the clock. Tag7 tests one register at two different times and uses a shared helper to pass the result to other registers. The [proof guide](lean/Tag7/README.md) explains the new clock. The [version history](papers/natural-halting/README.md) links each published manuscript to its proof.

## Author and license

**Nikita Miropolskiy** directed the search in which AI found the eight- and seven-symbol constructions. See the [research summary](papers/natural-halting/v4/research-summary.md) and [formalization record](formalization.yaml) for the roles of OpenAI ChatGPT (GPT 6.3 Astra) and Codex (GPT-6). The clock and reversible simulation build on [Lancelot de Ferrière's UT6](https://github.com/wraitii/tag-systems).

© 2026 Nikita Miropolskiy. The original papers, proofs, code, examples and documentation are licensed under [CC BY 4.0](LICENSE). The [external Lean sources](lean/README.md#provenance) used by the historical verifier retain their own terms.
