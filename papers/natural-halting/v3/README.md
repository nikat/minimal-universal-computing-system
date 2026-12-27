# Eight symbols suffice for universal 2-tag evaluation with natural halting

**Nikita Miropolskiy** · Version 3 · 27 December 2026 · [aiXiv:2612.11085v1](https://aixiv.online/pdf/2612.11085v1)

[PDF](aixiv/paper/Tag8.pdf) · [LaTeX](aixiv/paper/main.tex) · [Proof guide](../../../lean/Tag8/README.md) · [Experiments](../../../experiments/tag8/README.md) · [По-русски](../../../experiments/tag8/README.ru.md) · [Version history](../README.md)

One fixed eight-letter table evaluates every partial recursive function of finite arity, including arity zero. A function has **one finite input template**. After its arguments are substituted, the entire computation takes place in the queue. The decoder sees only the current word. It reports a defined value exactly once and the queue halts strictly later at the single letter `b`. On an undefined input every step exists and the decoder remains silent.

## How the alphabet shrinks

[Version 2](../v2/README.md) used ten letters. Version 3 stores two copies of each register at distances `4u` and `u` from the end of the clock. A zero test shifts the alignment of subsequent cells. Testing the second copy `3u` commands later lets both changes reach the end at the same time and cancel. The gates use the temporary change to update other registers. The new table dispenses with the delay letter `v`.

**Eight is sharp for the local identities in sections 16–17.** The bound assumes an eraser, eight clock equations and four data equations for a nonempty word. Production lengths are arbitrary. The proof uses the order of letters and linear algebra modulo 13. The minimum for unrestricted natural halting remains open.

## From the paper to Lean

The published preprint links to [revision `4126eb5722fe`](https://github.com/nikat/minimal-universal-computing-system/tree/4126eb5722feb82735f2412656353b9eae8a3bb4). The [archived draft](Tag8.pdf) links to [revision `99aafd7be994`](https://github.com/nikat/minimal-universal-computing-system/tree/99aafd7be994f2a8ee858353477aa19409c0c947). Both revisions have the same Lean sources. The independent [evaluation statement](../../../Challenge.lean#L409) and [lower bound](../../../Challenge.lean#L443) use the same definitions as the solution.

| Paper | What the proof checks |
| --- | --- |
| Theorem 1, sections 1–15 | [Tag8.eight_symbols](../../../Solution.lean#L65) enumerates the alphabet and gives the result and divergence equivalences for every input. |
| Lemmas 2–5, sections 4–9 | [Clock recovery](../../../lean/Tag8/Disturbance.lean#L117), [conditional gates](../../../lean/Tag8/Stage.lean#L77) and [simultaneous control of the rows](../../../lean/Tag8/Slot.lean#L49) implement the two-copy schedule. |
| Section 11 | [`Ends.emits`](../../../lean/Tag8/Physical.lean#L59) establishes the early emission on all three sweeps from the final cell. |
| Lemma 6, section 11 | [Program.lap](../../../lean/Tag8/Period.lean#L87) and [Program.finish](../../../lean/Tag8/Period.lean#L107) cover every individual pair deletion in a continuing or terminating period. |
| Lemma 7, section 13 | [Tag8.universal](../../../lean/Tag8/Universal.lean#L26) and [Tag8.reduction](../../../lean/Tag8/Universal.lean#L42) give one template for all initial register files of a standard counter machine with a chosen output. |
| Lemma 8, sections 14–15 | [Tag9.While.realizable](../../../lean/Tag9/Primitive.lean#L71) compiles all six schemes of partial recursion. [Tag8.While.evaluate](../../../lean/Tag8/Evaluator.lean#L20) connects the resulting program to the eight-letter system. |
| Corollary 9, section 15 | [Tag8.numbering](../../../lean/Tag8/Consequences.lean#L16) gives one template for all program numbers and inputs of a jointly partial recursive evaluator. |
| Corollary 10, section 15 | [Tag8.halting_reduction](../../../lean/Tag8/Consequences.lean#L78) reduces each domain to halting by length. [Tag8.stopsBy_iff](../../../lean/Tag8/Consequences.lean#L41) verifies the bounded test on arbitrary words. |
| Theorem 11 and Lemma 12, sections 16–17 | [Tag8.local_minimum](../../../Solution.lean#L78) checks that the table satisfies the [identities](../../../lean/Tag8/Local/Statement.lean#L25) and proves the bound for every finite alphabet. [Alignment](../../../lean/Tag8/Local/Alignment.lean#L143) supplies three independent directions in the kernel of the cubed production matrix. |
| Section 18 | [Compact templates](../../../lean/Examples/Compact.lean) cover arbitrary legal inputs. [`Compact.one`](../../../lean/Examples/Tag8.lean#L34) proves the exact times with [`Replay.sound`](../../../lean/Tag8/Replay.lean#L128). |

The paper uses the standard characterisation of computably enumerable sets as partial recursive domains. The theory of acceptable numberings and the binary reachability result cited in section 19 are external to the formal proof.

## Two reading notes

**Section 11.** During the last destructive command, the third sweep skips the single trigger letter. [Each clock cell](../../../lean/Tag8/Erase.lean#L40) emits only erasing letters `e`. The surviving [output blocks](../../../lean/Tag8/Destroy.lean#L63) emit copies of the tile `W`, which contains no `D`. The old word at this sweep also has no `D`. The decoder requires a `D` in its marker, so it stays silent throughout this sweep.

**Section 19.** [Cappallo's Theorem 1](https://hexagonmath.org/pdf/2612.00127v2#page=1) guarantees that the first report is correct and that any later reports agree. Tag8 guarantees exactly one report on each terminating encoded computation. Both systems halt by length.

## Reproduce

Run these commands from the repository root with Lean 4.37.1, Python 3.10 or newer and a C++17 compiler.

```sh
lake build
python3 scripts/check_tag8.py --compact --lean
python3 scripts/check_tag8.py --compact
```

The checks compare all seven initial words in Lean and Python and reproduce the [results in section 18](../../../experiments/tag8/compact.txt). C++ checks every deletion through the six halts and the exact silent return of `loop`. The Lean kernel verifies the report at step 6,529 and halt at step 10,014 of `one`. The [proof for arbitrary inputs](../../../lean/Examples/Compact.lean) gives the unique report or silent divergence independently of the timing runs.

The [archived examples](../../../experiments/tag8/README.md#archived-schedules) retain their original 16-pair slots. Omit `--compact` to reproduce the archive check or use `python3 scripts/check_tag8.py --extended` for both long logs. The [research encoder](../../../experiments/tag8/tag8.py) uses 64 pairs per slot and the general proof uses 256. The specialised clocks of section 18 use the same table and decoder, with a different layout. See the [verification guide](../../../lean/README.md) for Comparator and the independent kernels.

The [aiXiv archive](aixiv/README.md#reproduce-the-published-pdf) gives the build commands for the published edition. To rebuild the [archived draft](main.tex) with pdfLaTeX, Latin Modern and TikZ, use the commands below.

```sh
cd papers/natural-halting/v3
mkdir -p build
pdflatex -no-shell-escape -halt-on-error -output-directory=build main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=build main.tex
cmp build/main.pdf Tag8.pdf
```

The source suppresses timestamps and the trailer ID for byte-for-byte reproduction on the same TeX installation. Different TeX installations may produce different bytes.

## Earlier draft and credits

The [Tag8 research draft](https://github.com/nikat/minimal-universal-computing-system/tree/7f617e5bd83e2cbeddd5f2865e7bf3d23722c925/papers/tag8/v1) introduced the table, decoder and paired zero test. This revision gives a common schedule for the manuscript and the general Lean proof. It shares the source language, history and packing with the [intermediate nine-letter system](../../../lean/Tag9/README.md) and gives a finite-field proof of the local minimum. The [provenance record](../../../formalization.yaml) describes the sources and AI assistance. [CC BY 4.0](../../../LICENSE).
