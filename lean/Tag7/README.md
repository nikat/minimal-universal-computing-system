# A universal 2-tag system on seven symbols

[Paper v4](../../papers/natural-halting/v4/README.md) · [Theorem](../Tag7.lean#L27) · [Rules and decoder](Statement.lean) · [Examples](../../experiments/tag7/README.md) · [Verification](../README.md)

[**`Tag7.seven_symbols`**](../Tag7.lean#L27) gives one seven-letter table and
one decoder for every [partial recursive graph](../Tag9/Statement.lean)
of every finite arity. For each graph there is a single finite input
template. Substitution of the input values has two possible outcomes.

- A defined value appears at exactly one time. The queue subsequently
  reaches the singleton `b` and has no successor.
- On an undefined input the queue has a successor at every step and the
  decoder is always silent.

The [halting reduction](Consequences.lean#L79) uses only the ordinary test
for length below two. The [two-input corollary](Consequences.lean#L17)
uses one template for both program number and argument whenever the joint
evaluation graph is partial recursive.

## Read the statement first

The [seven productions](Statement.lean#L20) are fixed. A step removes two
letters and appends the production of the first. Write $C=P(G)$ for the
clock word and $W=P(b)$ for the data word. Each [template](Statement.lean#L59)
concatenates literals and blocks $W^{2^{r+4x_i}}$ with fixed offsets $r$.
It may drop the first letter of the result. The program determines the
template before the inputs are supplied.

The [decoder](Statement.lean#L88) accepts only words beginning with `zD`
and containing neither `d` nor `G`. It counts occurrences of `a` between
successive `D` letters, ignoring zero counts and any unfinished final group.
It requires a first count $5\cdot 2^{5+4H}$ followed by at least two counts,
all equal to 10. The answer is the exponent of 2 in $H+2$.
The decoder reads the current queue and has no effect on execution.

## Where the eighth symbol went

A **sweep** follows the letters already in the queue until all of them have
been consumed. Let $F_q$ concatenate the productions of positions of parity
$q$, numbered from zero. A sweep beginning with a cut of $q$ letters leaves
$F_q(w)$ with its own possible one-letter cut. If the last old letter needs
a partner, an earlier production must supply it. [Sweep](Sweep.lean) proves
this account in literal pair deletions. [Physical](Physical.lean) and
[Safety](Safety.lean) also exclude accidental reports inside a sweep.
The same [command lemma](Safety.lean#L97) applies for every choice of lanes,
including commands that remove clock cells. Its conclusion covers every
step strictly between command boundaries. The two boundary words are
checked separately by the decoder argument.

Three sweeps form one command. The first and second images of a clock cell
have odd length. The [third image](Cells.lean) of $C$ with any eraser
padding obeys the following equations for the three chosen parities.

| Lanes | Result of $F_k F_p F_q$ |
| --- | --- |
| $k=p$ | $C e^{2-q-p}$ |
| $k\ne p$ | $e C^{2-q-p}$ |

For instance, three even selections give `Cee`. The [Tag8 equations](../Tag8/Local/Statement.lean)
would give just `C`. The [explicit counterexample](../Examples/Tag7.lean#L12)
explains why Tag8's local lower bound permits this change. The global
minimum remains open.

On a data block the two first images of $W$ are `b` and `bbbbe`. Two
sweeps take $2m$ copies of $W$ to $m$ or $4m$ copies, according to the
first parity. Thus a positive exponent changes by one. At the low boundary
an odd intermediate word can switch the parity seen by the clock to its
right. [Data](Data.lean), [Rows](Rows.lean) and [Action](Action.lean)
prove these moves, including the boundary case.

### Testing one copy twice

Tag8 keeps two copies of each register. Tag7 places one data block per
register and adds a shared helper whose update phase is opposite to the
main blocks. At gate boundaries a main value $x$ has exponent $16+4x$.
The helper starts at exponent 20.

The [row positions](Gaps.lean) are $3u-1$ for $u=1024\cdot 8^j$.
Let $S$ delay a binary signal by one command and let $\Delta=1+S$ over the
two-element field. A signal $f$ with ones at $t$ and $t+u$ is
$\Delta^u$ of a single pulse at $t$. The difference at the tested row is
$\Delta^{3u} f$, which has ones precisely at $t$ and $t+4u$ because $4u$ is a
power of two. [Pulse](Pulse.lean#L22) proves this identity. [Motion](Motion.lean)
and [Perturb](Perturb.lean) track the actual parities across the row.

A [logical gate](Map.lean) uses three tests. The first lowers the helper
from 20 to 16 if the tested register is zero. The second tests the helper
and conditionally updates the other registers. The third tests the original
register again to restore the helper. [Relay](Relay.lean) proves that this
implements the specified gate.

## How the proof fits together

| Stage | What to check |
| --- | --- |
| Finite clock | [Book](Book.lean) assigns gates to stages. [Placement](Placement.lean) and [Route](Route.lean) separate their effects. [Journey](Journey.lean) turns safe exponent paths into silent physical runs. |
| Periodic execution | [Scale](Scale.lean) and [Calibration](Calibration.lean#L37) compute the size and padding from the program. [Stream](Stream.lean) proves the binary difference and period conditions. [Program](Program.lean#L74) proves a positive, silent path for each continuing round. |
| Final report | [Exit](Exit.lean#L23) and [Report](Report.lean) put the output at exponent $5+4H$ and the following rows at exponent one. The [scan](Readout.lean) now yields the required counts. |
| Natural halt | [Kill](Kill.lean) removes the helper and the low rows. [Meter](Meter.lean#L126) proves that the target $2^{k+1}+1+p$ of a remaining clock passes to $2^k+1+(1-p)$ on the next turn. [Collapse](Collapse.lean) and [Cargo](Cargo.lean) show that the clock vanishes and the remaining data shrink silently to `b`. |
| Compiler | [Lower](Lower.lean) selects a fixed initial history large enough for that final phase. [History](History.lean) and [Compile](Compile.lean) simulate the source machine and pack the result $v$ so that $H+2$ is $2^v$ times an odd number. |
| Universality | [Universal](Universal.lean) proves both equivalences for standard counter machines. [Evaluator](Evaluator.lean) applies the shared [WHILE compiler](../Tag9/Primitive.lean) to every partial recursive function. |

## Check a small example

The general construction prioritizes alphabet size. Even a small program
can have a prohibitively long compiled word. The [20-cell examples](../../experiments/tag7/README.md)
use separate short templates with the same rules and decoder.

```sh
lake build
python3 scripts/check_tag7.py --lean
```

[SevenFrames](../Examples/SevenFrames.lean) proves silent repetition for
every positive template index. [SevenFinish](../Examples/SevenFinish.lean)
proves the unique report and natural halt for every input to template zero.
[Replay](Replay.lean) verifies the executable queue against literal steps.
The kernel also checks [all 6,498 steps of `one`](Compact.lean).
[SevenTimes](../Examples/SevenTimes.lean) proves the initial length, the
unique reporting time and the halting time for **every** input to template
zero. In particular, input 126 reports 7. Run
`python3 scripts/check_tag7.py --times 126` to evaluate the formulas.

The [supplement](../../papers/natural-halting/v4/Checkpoints.pdf) gives the
first two letters and all positive closed counts at each command boundary.
[SevenChecks](../Examples/SevenChecks.lean#L125) connects each row to the
actual queue for every input. The prefix `zD` occurs at two of these
boundaries. Only the first has enough counts for a report.
