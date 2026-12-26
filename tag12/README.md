# Tag12

Tag12 is a fixed ordinary 2-tag system with 12 letters. The [argument](proof.md) gives a reduction from deterministic counter machines with the same output convention as [Tag13](../README.md). A terminating computation reports the result from the current word at least once, all reports agree, and the queue later halts at a single `e`. An infinite computation remains silent at every step.

**Verification status.** This directory contains a mathematical argument and executable tests. The repository's end-to-end Lean verification covers Tag13. [Cells.lean](Cells.lean) is a standalone draft for finite Tag12 identities, outside the verified project. The minimum possible alphabet remains open.

## The table

One step takes `αβw` to `wP(α)`. The system halts when fewer than two letters remain. Each character is one letter, case matters, and ε denotes the empty word.

| Role | Productions |
| --- | --- |
| Erasure and delay | `e → ε` · `z → e` · `y → z` |
| Clock D | `D → zydzz` · `d → G` · `G → DDDzDDyDezey` |
| Clock I | `I → yiz` · `i → H` · `H → yzyyyIIIIzII` |
| Counter | `a → b` · `b → t` · `t → aayzaaaeaeyeaeae` |

The two clock cells store a bit in their XOR. The third sweep applies the same correction to both bits, so it cancels on readout. This removes `v`. The new clock cores are 12 letters each, up from four. A separate change to the instruction schedule reduces each zero test to six commands and stores a register value r in 2^(4r) counter tiles. A zero register occupies one tile.

## Reproduce

Use Python 3.10 or later with assertions enabled. All imports use the standard library or the adjacent module. From the repository root run

```sh
python3 tag12/verify.py
python3 tag12/verify.py --literal id1 inc
python3 tag12/verify.py --short --literal id1 inc
```

| Program | Input | Initial letters | First report at step | Steps to halt | Final word |
| --- | --- | ---: | ---: | ---: | --- |
| Return 1 | Direct | 12,794 | 110,204 | 718,778 | `e` |
| Increment 0 | Direct | 50,398 | 11,693,004 | 14,039,419 | `e` |
| Return 1 | Short | 2,027 | 93,855 | 606,416 | `e` |
| Increment 0 | Short | 9,169 | 11,171,102 | 13,412,579 | `e` |

Each row reports 1 at exactly 12 steps. The short encoder trims the clocks and adds one unpacking sweep executed by the same table. The counts include this sweep. The direct and short inputs use the same decoder.

Without example names the test driver runs nine cases. These include both outcomes of a zero test, two successive simulated transitions, and a four-period prefix of a nonterminating program. The default simulation checks command boundaries. With `--literal` a second simulation removes actual pairs from a deque and checks the decoder at every step. The two simulations share the table and the group-counting routine. The driver compares all report times and values, step counts and final words. The finite checks also cover 32 cell cases, 12 counter cases, 32,352 clock transitions, 65,812 clock depth calculations, 452 schedules and ten history-transform runs at gate level.

To emit an initial word as a single line of ASCII text, run

```sh
python3 tag12/verify.py --short --emit inc.txt inc
```

The final newline is outside the alphabet. For a single tag step use `tag12.step(word)`. For an observation at any time, including time zero, use `tag12.decode(word)`. A return value of `None` means that no step exists or that the decoder is silent, respectively.

## Compile a machine

From this directory, a reversible one-edge example is

```python
from tag12 import reversible

machine = reversible(
    ["start", "halt"], {"out": 0},
    [("start", "inc", "out", "halt")], "out",
)
word, period = machine.encode(packed=True, shorten=True)
assert len(word) == 9169 and period == 256
```

The first state is the fresh entry and the last is the terminal halt. The edge tuple gives source, operation, register and destination. Operations are `inc`, `dec`, `zero`, `pos` and `nop`. Use `None` for the register of a no-op. Register names are strings without a leading `#`. For `reversible`, both directions must be deterministic and every reachable nonhalting configuration must have a next step. For an ordinary deterministic machine with a next step at every nonhalting configuration, use `standard` with the same arguments. It adds history and work registers. These machine properties are caller assumptions.

The encoder materializes the whole input word. Space grows exponentially with register values, and the history transformation can make even short programs expensive. The identity example uses the history and work slots. The increment example starts at the reversible entry point.

## Background

The clock method and reversible simulation originate in Lancelot de Ferrière's [six-symbol construction](https://github.com/wraitii/tag-systems). Tag12 builds on the three sweeps, counter tile and natural halting convention of [Nikita Miropolskiy's Tag13 preprint](../paper/Tag13.pdf). The paired clock update, six-command guard and code in this directory were developed with OpenAI ChatGPT under the contributor's direction.
