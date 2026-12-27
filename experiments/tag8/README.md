# Tag8 • Eight-letter 2-tag evaluation

[Paper](../../papers/tag8/v1/Tag8.pdf) · [LaTeX](../../papers/tag8/v1/main.tex) · [По-русски](README.ru.md)

Research draft for independent review. The manuscript gives a mathematical construction for all partial computable functions. The tests below exercise parts of that argument. The [Lean 4 file](../../lean/Tag8/Cells.lean) covers local identities only and has not been compiled here.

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

Each step removes two letters and appends the production of the first. Only the queue changes. A word of length below two is terminal. The decoder reads a single word. On an encoded terminating run it should report once, then the queue should eventually become `b`. There is no cycle test.

## Why two copies work

At a zero test the two copies reach the relevant size in different windows. Their distances to the end of the clock are in ratio 4 to 1. Scheduling the second hit later by the difference of those distances makes their delayed contributions cancel over the binary field. Before cancellation, the changes in parity operate the conditional gates. During cleanup the leading block changes the parity before the first clock cell. Every clock cell is then erased. The surviving output blocks coalesce and undergo repeated halving.

Section 13 proves a separate lower bound. The specific clock and data identities force a kernel of dimension at least three for the cubed production matrix and two independent cyclic spaces of dimensions three and two. Eight is optimal for these identities. This leaves other architectures open.

## Run the tests

Use a regular Python 3.10+ interpreter with assertions enabled and a C++17 compiler. Run these commands in this directory. The Python code uses only the standard library.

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
- `standard(states, values, edges, output)` converts a deterministic register machine to a gate programme. States are numbered from 0, with fresh entry 0 and terminal state last. Edges are `(source, operation, register, destination)` with `inc`, `dec`, `zero`, `pos` or `nop`. The caller supplies a valid source with progress at reachable nonterminal states. The paper explains how to choose one fixed interpreter. Materialising even tiny compiled machines via `.encode()` may exceed any practical memory.
- `model.py` and `verify.py` test exponents, folds and hit times, local word identities, and 16 small source reductions at the gate level. `periods.py` separately checks 80 live 4:1 clocks by direct padding updates, and sign schedules through 11 periods with result 2.
- `fast.py` generates only the small examples. It uses compact slots and chooses unused signs by dynamic programming before the run. The general proof uses 64-pair slots and explicit protective ramps. For `late`, the checked short schedule is rotated after its first gate before encoding. Both full-word simulators use the rotated word.
- `replay.cpp` carries out every deletion and append, with a separate table. It tests the decoder at every step. A cached count of forbidden letters and a prefix check skip provably negative cases. These are observation optimisations. They never affect the queue. `sweeps.py` checks the decoder only at sweep boundaries and counts the underlying literal steps.
- `alignment.py` exhausts two bounded families and checks the rank inequality by integer elimination. The proof for unbounded production lengths is in Section 13. The script includes counterexamples when hypotheses are dropped.

The literal runs cover gate programmes. They do not execute a full universal interpreter. A finite silent prefix alone cannot certify divergence.
