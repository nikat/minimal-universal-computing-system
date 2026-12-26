# Tag9 · nine symbols, a single report and a singleton halt

[Paper](../../papers/tag9/v1/Tag9.pdf) · [LaTeX](../../papers/tag9/v1/main.tex) · [По-русски](README.ru.md) · [Local Lean source](../../lean/Tag9/Cells.lean)

**Research draft for independent review.** The proposed mathematical proof is in the paper. There is no end-to-end Lean certification of Tag9 here. The earlier Tag10 formalisation covers a different table. The unrestricted minimum is open.

## The nine productions

| Clock | Data | Delay and erasure |
| --- | --- | --- |
| A → dvddevezeyey | a → b | v → y |
| d → G | b → aeaeaeaeza | y → z |
| G → AAevevevev | | z → e |
| | | e → ε |

Each step deletes two letters and appends the production of the first. No step exists if fewer than two letters remain. The decoder examines one word. It needs no program argument or clock position. The final word is the single letter b.

The clock regenerates in three sweeps. The data return to their original format in two. After six sweeps the two have synchronised. An odd block in the fifth sweep changes the alignment on the sixth. This implements a zero test without losing the clock programme. A reversible transformation eventually packs all arbitrary-sized data into H, with answer v₂(H+2). After readout only one data block needs to be reduced to a singleton.

## Reproduction

Run from this directory using Python 3.10 or newer, with assertions on and no third-party modules.

~~~sh
python3 verify.py --literal one
python3 verify.py --literal
python3 check_extra.py
python3 search8.py
~~~

- [tag9.py](tag9.py) contains the machine, decoder, gate compiler and source reduction.
- [verify.py](verify.py) checks local identities, gate cases, the source compiler and the [example words](examples). The default seven physical runs can use sweeps. The flag --literal also checks every deletion pair and every possible report using a deque. The results must agree exactly. See [checks.txt](checks.txt).
- [check_extra.py](check_extra.py) reconstructs the masks by cyclic differences, exercises erasure and checks 150 deterministic randomized schedules. See [extra.txt](extra.txt).
- [search8.py](search8.py) checks a particular eight-letter replacement with a different clock and tests mapped productions under all proper partitions. The scope of the negative result is limited to these tests. See [search8.txt](search8.txt) and the paper, Section 10.

The [C++ replay](replay.cpp) uses its own literal table, circular queue and decoder. Run the following to reproduce [replay.txt](replay.txt). There are over ten billion literal steps in the second run.

~~~sh
g++ -O3 -std=c++17 replay.cpp -o replay
./replay examples/one.txt 1000000
./replay examples/twice.txt 12000000000
./replay examples/loop.txt 1000000000
~~~

The step limits apply only to the verifier. The loop is checked for a finite prefix. Divergence in the theorem follows from the period invariant.

## Encoding examples

~~~python
from tag9 import Program, literal, standard

w = Program([0, 0, 0, 0], []).encode()
assert literal(w, 700000) == ('b', 608048, [(570491, 1)])

# A source machine with a single increment. Compile the gates only.
p = standard(2, [0], [(0, 'inc', 0, 1)], 0)
print(len(p.values), len(p.gates))
~~~

Program accepts an even number of registers, at least four. The order is Q, H and an even number of auxiliary Z registers. Each gate (i, changes) adds the indicated signed units to other registers when register i is zero. Decrements must be valid. The gate list repeats until Q is zero at its end, when all Z registers must be zero. The result is the two-adic valuation of H+2. The compiler enforces this convention on the simulation of a deterministic register machine.

For standard(states, values, edges, output) number states from 0, with a fresh entry and the terminal state last. Edges are (source, op, register, target). Allowed operations are inc, dec, zero, pos, nop. A decrement is enabled only for positive values. The last three operations are tests or a no-op. There must be exactly one enabled edge at a nonterminal configuration. Use None for the register of a no-op.

The examples are direct gate-level inputs. The compiler for ordinary machines is tested separately through the reversible history, packing and gate stages. The full encoder is mathematically finite but often far too large for a physical run. In particular, executing p.encode() on a compiled machine can exhaust memory. The scripts avoid that in the supplied source tests.
