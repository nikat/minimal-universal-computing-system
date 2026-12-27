# Four short runs of Tag7

[По-русски](README.ru.md) · [Seven rules](../../lean/Tag7/Statement.lean#L20) · [Proof guide](../../lean/Tag7/README.md) · [Python model](tag7.py)

All four queues use the same seven productions, the same decoder and a clock
with just 20 cells. They illustrate both outcomes of the universality theorem
on inputs small enough to run. The general compiler uses much larger clocks.

From the repository root, use Python 3.10 or later. The first command checks
all four examples. The second prints the exact initial queue for `one`.

```sh
python3 scripts/check_tag7.py
python3 scripts/check_tag7.py --word one
```

| Example | Template n | Input h | Initial length | Only report | Halt or return |
| --- | ---: | ---: | ---: | --- | --- |
| `one` | 0 | 0 | 1,030 | 1 at 1,906 | `b` at 6,498 |
| `zero` | 0 | 1 | 10,630 | 0 at 16,066 | `b` at 58,128 |
| `two` | 0 | 2 | 164,230 | 2 at 242,626 | `b` at 884,208 |
| `loop` | 1 | 0 | 2,380 | Silent | Initial queue at 168,317 |

Time zero is the initial queue. A step deletes a pair. The check examines
every configuration through the last one. For `loop`, equality of the entire
queue makes the silent run repeat. The return time need not be minimal.

## Build the initial queue

Write `C` for the production of `G`, and `W` for the production of `b`.
Both stand for words over the same seven letters. The clock has cells
numbered 0 to 19. Each cell consists of `C` followed by this many copies of
the eraser `e`, in order.

```text
1 1 1 0 2 0 2 0 1 1 1 0 2 1 1 0 2 1 2 1
```

Insert four blocks before the indicated cells. The repetition counts below
are ordinary integer powers.

| Before cell | Repeated word | Copies |
| ---: | --- | --- |
| 3 | `bbbbe` | $2^{1+4n}$ |
| 13 | `W` | $2^{6+4h}$ |
| 15 and 17, each | `W` | $2^{2+4n}$ |

Choosing $n$ fixes a [template](../../lean/Tag7/Compact.lean). Only the
block before cell 13 reads $h$. Even small indices grow expensive quickly.

## When exactly is the answer visible?

For template $n=0$, put $s=16^h$. The starting word has $390+640s$ letters.
The only report occurs at step $962+944s$. It is the exponent of two in
$h+2$. The word becomes the singleton `b` at step $3056+3442s$.

For instance, `one` reports 1 at step 1,906. Step 1,907 and every later
step are silent. At $h=126$ the answer is **7**, since $126+2=2^7$.
The word then has over $10^{154}$ letters. The following command evaluates
[the formulas proved in Lean](../../lean/Examples/SevenTimes.lean)
without building the word or replaying the run.

```sh
python3 scripts/check_tag7.py --times 126
```

## What Lean proves

- [`Compact.returns`](../../lean/Examples/SevenFinish.lean) covers $n=0$
  and **every** $h$. The unique answer is the exponent of 2 in $h+2$.
  Two commands prepare the report. The clock then disappears and the
  remaining data shrink to a single `b`.
- [`Compact.diverges`](../../lean/Examples/SevenFrames.lean) covers **every**
  $n>0$ and every $h$. After 32 commands the queue returns silently to
  its starting word. The proof uses the minimum exponents for this branch
  and checks that increasing them preserves the transitions.
- [`Compact.one`](../../lean/Tag7/Compact.lean) also certifies the exact
  report and halt times of `one` by direct kernel reduction.

For an independent execution of all four traces, run

```sh
lake build
python3 scripts/check_tag7.py --lean
```

The [checker](../../scripts/check_tag7.py) compares all seven productions
and the initial queues letter for letter. Python and [Lean](../../lean/Examples/SevenSeeds.lean)
each check all report times, values and endpoints. Lean uses a [verified
two-list queue](../../lean/Tag7/Replay.lean) so most steps need no full scan.
