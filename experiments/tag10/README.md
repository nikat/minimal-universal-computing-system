# Tag10

[Russian guide](README.ru.md) · [Table, encoder and simulator](tag10.py) · [Checks](verify.py) · [Example inputs](examples)

Tag10 is a ten-symbol ordinary 2-tag evaluator. A step deletes the first two letters and appends the production of the first. The queue stops when fewer than two letters remain. The construction gives exactly one correct report from the current word on a terminating run, followed by a halt at a single `e`. On a divergent run the decoder must stay silent at every step.

**Lean verification.** The [proof guide](../../lean/Tag10/README.md) covers the current Lean 4.37.1 reduction. Run `lake build` from the repository root to check it. Use `python3 lean/verify.py --smoke` to replay the Lean 4.19.0 proofs cited in the paper and [compare](check_lean.py) the seven Lean inputs with the Python encoders and archived examples. Sections 9–13 of the [paper (v2)](../../papers/natural-halting/v2/Tag10.pdf) give separate mathematical proofs of the two restricted lower bounds.

## The ten rules

Letter case matters. The letter `e` and the empty word ε are distinct.

| Role | Productions |
| --- | --- |
| Clock | `A → dvddevezeyey` · `d → G` · `G → AAevevevev` |
| Counter | `a → b` · `b → t` · `t → aayaaeaeaeyeaeae` |
| Delay and erasure | `v → y` · `y → z` · `z → e` · `e → ε` |

One clock supplies shifted copies of a periodic bit stream. Counter positions are chosen so that the required shifts for a conditional update are distinct. Decreasing an exponent of zero changes the third sweep. A final such event starts two stages of cleanup.

## Reproduce

Run from the repository root with Python 3.10 or newer, with assertions enabled. The scripts use only the standard library and local modules.

```sh
python3 experiments/tag10/verify.py --literal return1 plus
python3 experiments/tag10/crosscheck.py
```

For all seven examples and the two finite searches, run

```sh
python3 experiments/tag10/verify.py --literal
python3 experiments/tag10/search.py
python3 experiments/tag10/clock_search.py
```

The full literal run checks 368,434,055 pair deletions and can take several minutes. Omit `--literal` for a faster simulation by sweeps. The example files contain one word each. Strip the trailing newline before executing a word.

| Input | Initial letters | Report step | Value | Steps checked | Last word |
| --- | ---: | ---: | ---: | ---: | --- |
| [return1](examples/return1.txt) | 7,537 | 4,754,363 | 1 | 4,764,518 | `e` |
| [plus](examples/plus.txt) | 11,711 | 17,689,394 | 1 | 17,707,986 | `e` |
| [minus](examples/minus.txt) | 12,669 | 16,925,353 | 0 | 16,943,102 | `e` |
| [stop](examples/stop.txt) | 12,677 | 16,850,600 | 0 | 16,868,571 | `e` |
| [twice](examples/twice.txt) | 28,037 | 35,432,932 | 0 | 35,450,903 | `e` |
| [branch](examples/branch.txt) | 44,423 | 261,426,396 | 0 | 261,497,053 | `e` |
| [loop](examples/loop.txt) | 7,537 | — | — | 15,201,922 | Finite prefix |

The [reference log](checks.txt) records six terminating examples with one report each and a silent prefix of a loop. These inputs exercise the gate compiler. The [second encoder](crosscheck.py) reproduces the seven words using binary subset sums. Its [log](crosscheck.txt) also covers three reversible increment schedules and the first three literal sweeps of the large increment example.

## Use the encoder

From this directory, run the following Python example.

```python
from tag10 import Program, literal

program = Program([0, 0], 1, [(1, {0: 1})])
word = program.encode()
assert literal(word, 18_000_000) == ("e", 17_707_986, [(17_689_394, 1)])
```

Register 0 holds the output. The second argument selects the halt flag. Each gate tests a register for zero and adds signed unit changes to other registers when the test succeeds. A firing decrement requires a positive target. The halt flag is checked after the list.

Use `standard` for a deterministic register machine with fresh entry, terminal halt and exactly one enabled edge at every nonterminal configuration. Use `reversible` directly only when backward determinism and forward progress on the run also hold. The compiler materializes the word. Space grows exponentially with register values and the number of counters.

## Limits of the search

[Partition and schedule search](search.py) · [Results](search.txt) · [Nine-letter clock search](clock_search.py) · [Results](clock_search.txt)

The searches cover specified ways to merge letters, balanced conditional updates and a bounded clock template. The unrestricted minimum remains open. The [Tag12 baseline](baseline_tag12.txt) comes from the earlier [Tag12 experiments](../tag12/README.md).

The construction builds on Lancelot de Ferrière's [UT6](https://github.com/wraitii/tag-systems) and the [Tag13](../../papers/natural-halting/v1/Tag13.pdf) and [Tag12](../tag12/proof.md) constructions. OpenAI ChatGPT assisted with the manuscript, code and experiments.
