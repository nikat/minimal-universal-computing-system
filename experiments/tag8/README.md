# Tag8 • Eight-letter 2-tag evaluation

[Version 3 PDF](../../papers/natural-halting/v3/Tag8.pdf) · [Proof map](../../papers/natural-halting/v3/README.md) · [Research draft](https://github.com/nikat/minimal-universal-computing-system/blob/7f617e5bd83e2cbeddd5f2865e7bf3d23722c925/papers/tag8/v1/Tag8.pdf) · [Draft source](https://github.com/nikat/minimal-universal-computing-system/blob/7f617e5bd83e2cbeddd5f2865e7bf3d23722c925/papers/tag8/v1/main.tex) · [По-русски](README.ru.md)

[The Lean proof](../../lean/Tag8/README.md) covers arbitrary partial recursive functions of finite arity. The [table and decoder](../../lean/Tag8/Statement.lean) agree with the research draft. Version 3 and Lean use a longer schedule, with 256 pairs per slot and a factor of four between consecutive copy distances. The research encoder here uses 64 pairs. The archived examples use 16. The compact examples below specify the entire clock directly.

| First letter | Appended word |
|---|---|
| D | zydzz |
| d | G |
| G | DDDzDDyDezey |
| y | z |
| z | e |
| e | empty |
| a | b |
| b | aeaeaeaeza |

Each step removes two letters and appends the production of the first. Only the queue changes. A word of length below two is terminal. The decoder reads a single word. On an encoded terminating run it reports once, then the queue reaches `b`. There is no cycle test.

## Why two copies work

At a zero test the two copies reach the relevant size in different windows. Their distances to the end of the clock are in ratio 4 to 1. Scheduling the second hit later by the difference of those distances makes their delayed contributions cancel over the binary field. Before cancellation, the changes in parity operate the conditional gates. During cleanup the leading block changes the parity before the first clock cell. Every clock cell is then erased. The surviving output blocks coalesce and undergo repeated halving.

Sections 16–17 of version 3 prove the lower bound from section 13 of the research draft. The specific clock and data identities force a kernel of dimension at least three for the cubed production matrix and two independent cyclic spaces of dimensions three and two. [Lean proves the same restricted minimum](../../Solution.lean#L78) by working modulo 13 after normalizing the clock and data columns. Other constructions remain open.

## Compact clocks

Run `python3 scripts/check_tag8.py --compact` from the repository root. After `lake build`, use `python3 scripts/check_tag8.py --compact --lean` to compare all seven words byte for byte with Lean and replay `one` in Lean. For the initial words alone, run `python3 experiments/tag8/compact.py --write /tmp/tag8-words`.

| Input | Q, H | Letters | Cells | Report step | Value | Halt or return step |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| one | 0, 0 | 1,638 | 16 | 6,529 | 1 | 10,014 |
| zero | 0, 1 | 328,038 | 16 | 1,459,009 | 0 | 2,180,574 |
| inc | 0, 0 | 1,840 | 32 | 4,105,155 | 0 | 4,827,327 |
| dec | 1, 0 | 288,523 | 128 | 3,138,198 | 1 | 3,145,976 |
| skip | 0, 1 | 58,717 | 128 | 6,612,110 | 0 | 7,337,951 |
| late | 1, 0 | 24,641 | 128 | 11,211,264 | 1 | 11,219,042 |
| loop | 1, 0 | 42,438 | 16 | silent | — | 8,846,991 to the same word |

All counts are ordinary pair deletions. The change is in the initial word. The table, decoder and stopping rule are identical. [Python](compact.py) checks whole sweeps and replays `one` step by step. [C++](replay.cpp) checks every observation and compares the entire queue with its initial contents at the end of `loop`. [Expected results](compact.txt) give the name, initial length, cell count, report time, value, final time and outcome.

The [Lean proof](../../lean/Examples/Compact.lean) verifies each clock for unbounded counters. There are five blocks in order, the trigger, two H copies and two Q copies. Their exponents are fixed bases plus eight times Q, H, H, Q and Q respectively. For `one`, `zero` and `loop` the bases are `(3,6,6,2,2)`. Cut the first letter. Insert the four register blocks after cells 3, 5, 7 and 13. Cell i, numbered from zero, has an extra `e` when bits i and i+1 of `0xb783` differ. This gives the same template for all three inputs. No gate runs during substitution.

- At Q = 0 one pair of commands prepares a report of the exponent of 2 dividing H+2. At positive Q, 16 pairs return silently to the start.
- `inc` uses the same data. Its 32-cell clock increments both H copies before the test. If Q is positive the rest of the period undoes the increment.
- `dec` decrements a positive Q at H = 0. `skip` increments Q at H = 0. Both clocks update the trigger along with the two Q copies. At positive H both leave Q unchanged.
- `late` starts at the Q test of `dec` with Q still positive. It crosses the period boundary before the decrement.

The finite checks in Lean cover the smallest exponents in each branch. The [movement theorem](../../lean/Tag8/Device.lean) accounts for every deletion, including silence between sweep boundaries. [Translation of the exponents](../../lean/Tag8/Checks.lean) handles all larger inputs. These four clocks specialise small gate programs. They do not impose the general compiler's spacing or slot size.

## Archived schedules

From the repository root, `python3 scripts/check_tag8.py` runs the model and alignment checks, regenerates all seven inputs, compares each byte with the archive and replays `one` in both C++ and Python. Add `--extended` to reproduce both complete logs. All generated files stay in a temporary directory.

After `lake build`, run `python3 scripts/check_tag8.py --lean`. Python passes the short schedules to [Lean](../../lean/Examples/EightSeeds.lean), which computes the initial words and replays every step of `one` using the [verified checker](../../lean/Tag8/Replay.lean). The script compares each Lean word with the archive.

For manual checks use a regular Python 3.10+ interpreter with assertions enabled and a C++17 compiler. Run these commands in this directory. The Python code uses only the standard library.

```sh
python3 verify.py > new-checks.txt && diff -u checks.txt new-checks.txt
python3 periods.py > new-periods.txt && diff -u periods.txt new-periods.txt
python3 alignment.py > new-alignment.txt && diff -u alignment.txt new-alignment.txt
python3 fast.py
g++ -O3 -std=c++17 replay.cpp -o replay
./replay examples/one.txt 30000000
```

Expected first report at 23,455,651 with value 1. The final word is `b` after 23,614,571 steps. Instead of generating inputs with `fast.py`, you can unpack [examples.zip](examples.zip) with `python3 -m zipfile -e examples.zip .`. Each text file contains one initial word followed by a newline.

Full replays take longer. The last case alone executes more than five billion literal steps. Limits below are test budgets. A budget expiration leaves the queue unchanged at that instant and says nothing about later halting.

```sh
(
  for f in one zero inc dec skip
  do
    ./replay examples/$f.txt 20000000000
  done
  ./replay examples/loop.txt 1000000000
  ./replay examples/late.txt 30000000000
) > new-literal.txt
diff -u literal.txt new-literal.txt
python3 sweeps.py > new-sweeps.txt && diff -u sweeps.txt new-sweeps.txt
```

| Input | Operation | Report | Halt step |
|---|---|---:|---:|
| one | Q=0, H=0 | 1 | 23,614,571 |
| zero | Q=0, H=1 | 0 | 138,778,691 |
| inc | increase H to 1 | 0 | 476,881,404 |
| dec | decrease Q to 0 | 1 | 1,272,856,568 |
| skip | H is positive, skip the update | 0 | 3,182,043,011 |
| late | cross a period boundary, then decrease Q | 1 | 5,589,537,911 |
| loop | Q stays positive | silent through step 1,000,000,000 | budget reached |

[Literal C++ log](literal.txt) · [Full-word Python sweep log](sweeps.txt) · [Gate and clock checks](checks.txt) · [Longer sign tests](periods.txt) · [Alignment tests](alignment.txt)

## What the code checks

- `tag8.py` defines the table, step, decoder, general schedule, encoder and register-machine compiler. In a gate programme the registers are Q, H, then auxiliaries. A gate `(i, changes)` applies signed unit changes to other registers if register i is zero. A legal programme never underflows and has zero auxiliaries on exit. Its answer is the exponent of 2 dividing H+2.
- `standard(states, values, edges, output)` converts a deterministic register machine to a gate programme. States are numbered from 0, with fresh entry 0 and terminal state last. Edges are `(source, operation, register, destination)` with `inc`, `dec`, `zero`, `pos` or `nop`. The caller supplies a valid source with progress at reachable nonterminal states. Section 15 of version 3 covers the two-input evaluation graph for a fixed interpreter. Materialising even tiny compiled machines via `.encode()` may exceed any practical memory.
- `model.py` and `verify.py` test exponents, folds and hit times, local word identities, and 16 small source reductions at the gate level. `periods.py` separately checks 80 live 4:1 clocks by direct padding updates, and sign schedules through 11 periods with result 2.
- `fast.py` generates only the small examples. It uses compact slots and chooses unused signs by dynamic programming before the run. The research model uses 64-pair slots and explicit protective ramps. For `late`, the checked short schedule is rotated after its first gate before encoding. Both full-word simulators use the rotated word.
- `replay.cpp` carries out every deletion and append, with a separate table. It tests the decoder at every step. A cached count of forbidden letters and a prefix check skip provably negative cases. These are observation optimisations. They never affect the queue. `sweeps.py` checks the decoder only at sweep boundaries and counts the underlying literal steps.
- `alignment.py` exhausts two bounded families and checks the rank inequality by integer elimination. Section 13 of the research draft proves the general alignment lemma. The [Lean argument](../../lean/Tag8/Local/Alignment.lean) specialises it to the clock equations and permits arbitrary production lengths. The script includes counterexamples when hypotheses are dropped.

The literal runs cover gate programmes. They do not execute a full universal interpreter. A finite silent prefix alone cannot certify divergence.
