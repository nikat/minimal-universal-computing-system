# Eight-letter 2-tag evaluation in Lean

[Paper](../../papers/natural-halting/v3/Tag8.pdf) · [Theorem map](../../papers/natural-halting/v3/README.md) · [Challenge](../../Challenge.lean#L301) · [Solution](../../Solution.lean) · [Examples](../Examples/Tag8.lean) · [Physical inputs](../../experiments/tag8/README.md)

## The result

[`Tag8.eight_symbols`](../../Solution.lean#L65) proves that this alphabet has
exactly eight letters and this one table evaluates every partial recursive
function of finite arity. Letter case matters.

| Letter | Production | Letter | Production |
| --- | --- | --- | --- |
| `D` | `zydzz` | `a` | `b` |
| `d` | `G` | `b` | `aeaeaeaeza` |
| `G` | `DDDzDDyDezey` | `z` | `e` |
| `y` | `z` | `e` | empty word |

[Statement](Statement.lean) defines the machine, template and decoder. Choose
the template once for a function, before seeing any input. Its pieces are
fixed words and blocks of `2^(base + 8*x[i])` copies of the production of `b`.
A single fixed bit can drop the first letter. The general compiler here
starts with an uncut word. Filling the template never runs the source.

Each step removes the front pair and appends the production of its first
letter. The decoder inspects only the current word. On a defined input it
reports once, at a literal pair deletion time, and the queue halts strictly
later at `b`. For an undefined input a word exists at every time and all
observations are silent. No instruction is supplied after the initial word.

[Consequences](Consequences.lean) proves the following specializations.

- `numbering` gives one template for all program numbers and arguments when
  their joint evaluation graph is partial recursive.
- `halting_reduction` reduces the domain to reaching a word of length below
  two, independently of the decoder.
- `stopsBy_iff` and `halting_test` characterize this event by bounded tests.

## Reading the proof

| Part | What to check |
| --- | --- |
| [Cells](Cells.lean), [Data](Data.lean), [Trace](Trace.lean) | The two possible paddings of a clock cell, the data tile and the lanes of three successive sweeps. |
| [Sweep](Sweep.lean), [Physical](Physical.lean), [Execution](Execution.lean) | Literal pair deletions, including the unpaired last old letter. `Move` is positive and silent in its interior. `Goes` also requires silence at its start. |
| [Line](Line.lean), [Pair](Pair.lean), [Device](Device.lean) | The physical queue interleaves clock cells and powers of the tile. A pair of commands performs three signed exponent changes. A zero after the second change can switch the third lane downstream. |
| [Disturbance](Disturbance.lean), [Clock](Clock.lean), [Events](Events.lean) | Place X and Y at distances `4u` and `u` from the end. Delay Y by `3u` commands. `Spacing.end_zero` protects the last gap during the change. `Spacing.recovered` restores all gaps afterward. |
| [Run](Run.lean), [Checks](Checks.lean), [Rows](Rows.lean), [Balance](Balance.lean), [Buffers](Buffers.lean) | Short finite rows are checked by reduction. Bounds and translation of the exponents lift these cases to unbounded registers. Inactive slots raise the exponents, process balanced rows and restore the starting values. |
| [Bank](Bank.lean), [Gate](Gate.lean), [Window](Window.lean) | An ordinary zero test occupies two windows. The two copies agree again after the second. A separate preparation gate lowers the trigger on termination. |
| [Lift](Lift.lean), [Shape](Shape.lean), [Position](Position.lean), [Placement](Placement.lean), [Stream](Stream.lean) | Assign the control bits. Each refinement divides a residue into four children. At most two children are constrained by active windows. A free child corrects the XOR. |
| [Fold](Fold.lean), [Column](Column.lean), [Slot](Slot.lean) | Differences of the actual control stream give the prescribed mask at each copy. The terminal slot also needs one specific B column. |
| [Readout](Readout.lean), [Erase](Erase.lean), [Destroy](Destroy.lean), [Terminal](Terminal.lean), [Tail](Tail.lean) | The selected word encodes the exponent of two in `H+2`. The front tile switches the lane before the first cell. After erasure the two output blocks coalesce, then halving reaches the singleton. |
| [Windows](Windows.lean), [Stage](Stage.lean), [Period](Period.lean) | `Program.lap` gives a positive, silent run to the next initial phase. `Program.finish` gives a unique report and a later halt. |
| [Seed](Seed.lean), [Format](Format.lean) | A packed XOR triangle computes all initial paddings. `Program.render` identifies the filled template with the physical starting word. |
| [Lower](Lower.lean), [Compile](Compile.lean), [Universal](Universal.lean), [Evaluator](Evaluator.lean) | Assemble the register-machine simulation, handle finite and infinite runs and lift the theorem to partial recursion. |

### Shared source language

The [numerical definitions](../Tag9/Statement.lean) are those of Tag9.
Zero, successor, projection, composition, primitive recursion and minimization
are compiled by [the existing while-language proof](../Tag9/Primitive.lean).
The reduction also reuses the [history machine](../Tag9/HistoryRun.lean),
[packing](../Tag9/Transfer.lean) and [three gate passes](../Tag9/Passes.lean).
The eight-letter proof takes the resulting gate list and builds a new physical
simulation. It does not apply the nine-letter universality theorem.

### The general schedule and compact examples

The general proof uses 256 pairs per slot. Each gate window has 96 leading
pairs, a 32-pair core and 128 trailing pairs. The active zero-test events have
offsets 108 and 110. The report is at offset 109 of the terminal slot. Offsets
start at zero. Every consecutive copy distance changes by a factor of four.

The [research model](../../experiments/tag8/tag8.py) uses 64 pairs per slot.
The [archived schedules](../../experiments/tag8/fast.py) use 16 pairs and
an offline search for unused signs. Both retain the ratio 4 to 1 within
each pair of copies. Fully compiled words can be impractically large.

[Compact](../Examples/Compact.lean) specialises four small programs directly
to 16, 32 or 128 cells. Each is a fixed [template](Statement.lean). Putting
Q in the trigger as well as in both register blocks removes the separate
preparation gate. The compiler for arbitrary machines is unchanged.

- [`Ends.emits`](Physical.lean#L59) checks the final cell under both paddings
  and every choice of three lanes. At each sweep a production before the last
  old letter supplies a partner if needed. There is no minimum clock size
  beyond the ordered gaps and a final cell.
- `Frame.check` checks adjacent XORs, the lanes, the possible zero hits
  and the five exponent tracks. `Frame.along` turns a successful check
  into a positive, silent path of literal deletions using [`Device.move`](Device.lean#L63).
  A track that never hits zero admits any nonnegative shift. This gives the
  proofs for unbounded inputs without expanding their data blocks.
- `returns` and `diverges` cover the branches without hits. For H = 0,
  `dec` counts a positive Q down, `late` starts at the test before the
  next decrement and `grows` proves silent divergence by repeated increments.
  In particular, `loop` at Q = 1, H = 0 has an exact silent return.

## Why these local identities need eight letters

[`Tag8.local_minimum`](../../Solution.lean#L78) verifies the
[identities](Local/Statement.lean) for this table and proves that any table
satisfying them has at least eight letters. There are eight equations for the
clock, four for a nonempty data word and one erasing rule. The production
lengths are arbitrary. The theorem leaves other constructions open.

1. [Matrix](Local/Matrix.lean) and [Counts](Local/Counts.lean) count letters
   under substitution. With production matrix M, the clock and data give
   `M³[C e] = 6[C e]` and `M²[W] = 5[W]`. Remove common factors of 13 from
   each vector before reducing modulo 13. Both vectors remain nonzero.
2. [Alignment](Local/Alignment.lean) uses the order of letters. Two selected
   outputs are `e` and `ee` although the corresponding totals agree. This
   forces three independent vectors in the kernel of M³.
3. [Orbit](Local/Orbit.lean) proves that the clock and data contribute three
   and two further independent vectors. The sixth power acts on the three
   spaces by 10, 8 and 0 modulo 13, so their sum is direct.
4. [Size](Local/Size.lean) converts the injection of eight-coordinate vectors
   into the alphabet's coordinate space into the inequality `13^8 ≤ 13^n`.

The finite calculations in the proof concern the field with 13 elements.
The [bounded table search](../../experiments/tag8/alignment.py) is a separate
test of a more general alignment lemma from the research draft.

## Check from the repository root

```sh
lake build
lake env leanchecker --verbose Tag8 Tag9 Tag10 Solution Examples
python3 scripts/check_tag8.py --compact --lean
python3 scripts/check_tag8.py --compact
```

[EightSeeds](../Examples/EightSeeds.lean) builds all seven compact inputs in
Lean. Python independently generates and compares them. For `one`,
[`Tag8.Compact.one`](../Examples/Tag8.lean#L34) applies
[`Replay.sound`](Replay.lean#L128) by kernel reduction, checking the
decoder after every deletion. It certifies the exact report and halt times.
The last command replays all seven compact cases in C++ and Python.

Omit `--compact` for the original seven archived words. With `--lean`,
Lean constructs them from Python schedules and replays all 23,614,571
steps of the original `one`. Use `python3 scripts/check_tag8.py --extended`
for the long C++ and Python logs. See the [verification guide](../README.md) for
the sandboxed Comparator run on Linux.
