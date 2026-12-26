# Ordinary 2-tag systems with natural halting

[Publication history](../papers/natural-halting/README.md) · [Tag12 examples](../experiments/tag12/README.md#reproduce) · [Tag13 examples](#examples-and-limits)

The package builds three developments in Lean 4.19.0. The [Tag10 proof guide](Tag10/README.md) covers the shared clock, the unique output and the singleton halt. See [`Tag10.universal`](Tag10/Machine.lean) and [`Tag10.evaluation`](Tag10/Evaluation.lean).

The [Tag12 proof guide](Tag12/README.md) covers the twelve productions, paired clocks, six-command guard, decoder, and both input formats. Its main theorems are [`Tag12.universal`](Tag12/Machine.lean) and [`Tag12.evaluation`](Tag12/Evaluation.lean).

## Tag13

This package proves an effective simulation of standard deterministic counter
machines in Lean 4.19.0. The main result is `Tag13.universal` in
[Tag13/Machine.lean](Tag13/Machine.lean). An independent reader can inspect
the word semantics, source hypotheses and decoder without reading the compiler.

## Reproduce

Install [Lean via elan](https://lean-lang.org/install/) and Python 3.10 or newer.
From the directory containing this file run

```sh
python3 verify.py --smoke
```

The first run needs network access for Lean 4.19.0 and two pinned upstream
Lean source files. No Mathlib or third-party Python packages are needed.
Use `python3 verify.py` to omit the optional Python queue cross-checks. Both commands build and replay all three developments.
The script fetches missing dependencies only, checks their SHA-256 digests
and stops on a mismatch. Once the sources and toolchain are present the Lean
checks can be run offline.

```sh
python3 verify.py --deps-only
lake build
lake env lean --run Replay.lean
python3 smoke.py
python3 ../experiments/tag12/check_lean.py
python3 ../experiments/tag10/check_lean.py
```

`Replay.lean` passes declared safe constants from each project and dependency
module to Lean's kernel in the environment of that module's imports.
It rejects new axiom declarations and direct references to `sorryAx`.
The module-by-module approach keeps compiler-generated private declarations
from different modules separate. Replay requires both main theorems in each
namespace. The standalone driver uses Lean's `withImportModules` to release
each temporary environment before opening the next one. Only the IO driver
needs this unsafe memory-management API. The proofs do not import the driver.
Replay invokes the same Lean kernel a second time.

## The Tag13 model

The alphabet is case-sensitive. The rules below are the entire table.
The empty string is written as epsilon.

```text
e -> epsilon       z -> e         y -> z       v -> yyyy
I -> izii          D -> dzdd      i -> H       d -> G
H -> evII          G -> DDev      a -> b       b -> t
t -> aayzaaaeaeyeaeae
```

The step on a word starting with x,y deletes that pair and appends the
production of x. Lengths zero and one have no successor. The queue is the
entire machine state. Neither the decoder nor the proofs supply control
information to the step function.

## The theorem

For any source machine `m`, initial register file `input`, output register
`o`, and proof `std : ReversibleCounter.Standard m`, let
`w := Tag13.encode m input o std`. Then

```lean
(∀ v, Tag13.Returns w v ↔ Tag13.Outputs m input o v) ∧
(Tag13.Diverges w ↔ ¬Tag13.Halts m input)
```

* `Returns w v` gives a time a strictly before b when the fixed decoder
  reports v. At time b the literal queue is exactly [e], with no successor.
  Every observation during the entire run is silent or reports v.
* `Diverges w` gives a configuration at **every** natural time, with a
  silent decoder. No comparison between separate snapshots is required.
* The source has finite enumerations of states, registers and edges.
  It has no incoming edge to entry, no outgoing edge from halt, and
  exactly one enabled edge in every nonterminal configuration. These
  properties are the four fields of `Standard`. No hypothesis involves
  the tag queue or a bound on the source run. Source instructions are
  no-op, increment, positive decrement, zero test and positive test.
  A fresh entry state and the usual pair of disjoint zero and positive
  branches put ordinary register programs in this form.

### From the simulation to Theorem 1 of the 15-symbol paper

[Tag13/Evaluation.lean](Tag13/Evaluation.lean) makes the first report and the
two numerical inputs explicit. The lemma `Returns.first` takes the least
reporting time and proves silence at every earlier step. The theorem
`Tag13.evaluation` transfers the graph of any two-input partial function
realized by a fixed standard counter machine. Its only realization hypothesis
is about the source machine. It gives the first correct report, agreement of
every report, subsequent singleton halt, and silent divergence off the graph.

Fix an acceptable numbering of the partial computable functions. Take
`graph code x y` to mean that program code on input x returns y. The classical
universality of register machines supplies a fixed interpreter for this graph
with two distinct input registers p, i and output register o (Minsky,
*Computation: Finite and Infinite Machines*, 1967, chapters 11 and 14).
Use a new start state with one unconditional edge into the old start, a
terminal halt, and disjoint decrement-if-positive and zero-test branches.
The resulting machine satisfies `Standard`. Choose finite indices and
computable equality for its states, registers and edges. With this machine
fixed, `initial m std p i o code x` is an effective finite-word construction
on two numbers. It initializes the other registers to zero and does not
execute the interpreter to discover whether the input terminates. This
specialization gives the claimed upper bound.

The existence of that universal register interpreter is the external
computability-theory result. Its construction from a Turing machine or a
partial-recursive evaluator is outside this Lean development. No minimality,
priority or peer review is claimed.

## What to inspect

| File or definition | Role |
| --- | --- |
| [Basic](Tag13/Basic.lean), [Counter](Tag13/Counter.lean) | Alphabet, productions, projections, tile identities |
| [Trace](Tag13/Trace.lean), [Physical](Tag13/Physical.lean) | Literal step, boundary cuts, silent intermediate words |
| [Blocks](Tag13/Blocks.lean), [Layout](Tag13/Layout.lean) | Arbitrary counter sizes, periodic clocks, live and destructive sweeps |
| [Rows](Tag13/Rows.lean), [Guard](Tag13/Guard.lean) | Realization of control rows and the 12-command zero guard |
| [Code](Tag13/Code.lean), [Period](Tag13/Period.lean) | Terminal counter balance, return flag and padding |
| [Read](Tag13/Read.lean), [Lap](Tag13/Lap.lean) | Total single-word decoder, regular and final periods |
| [Execution](Tag13/Execution.lean), [Machine](Tag13/Machine.lean) | Timed semantics, arbitrary runs, source transformation, main theorem |
| [Evaluation](Tag13/Evaluation.lean) | First report and two-input function evaluation |
| [Examples](Tag13/Examples.lean), [All](Tag13/All.lean) | Instantiations and printed axiom dependencies |

The accepted main theorem uses only `propext`, `Classical.choice` and
`Quot.sound`. The encoder's printed dependencies are `propext` and
`Quot.sound`. Its definition is executable. The decoder depends on
`propext`. The output parser uses only the current finite word.

## Why a halt leaves exactly one letter

Every ordinary row is a triple of sweeps. At a clock cell the local pair
of parity bits 00, 01 or 11 regenerates the cell. The pair 10 destroys
its core and emits one e for a new set bit. Underflow of an ordinary
tested register flips the second-sweep lane partway through the queue.
The third-sweep lane then keeps both sides live. Only the final counter,
when the simulated halt flag is set, makes 10 hold throughout the clock
sections while all other counters are incrementing. Their tiles disappear.

The surviving e count has the same parity as the sum of the next row's
clock masks. That parity is odd by construction, since the next hypothetical
row starts on lane 1 and ends on lane 0. The remaining e letters vanish
in pairs. See `Fits.wipe`, `unary_odd`, `last_command` and `erase`.

## Examples and limits

`Tag13.Examples.increment_all` proves the result n+1 for all n.
`countdown_three` exercises a non-reversible program and returns zero.
`silence_all` proves divergence with no reports for every input to a loop.

`Smoke.lean` emits two concrete initial words. The separate Python interpreter
checks every observation using a running count of disallowed letters.
The identity example uses the full encoder. For the already reversible
increment example it uses `revWord` directly, avoiding the history transformation.
Both have explicit source-level proofs in that file.

| Initial word | Letters | First report | Steps to singleton e |
| --- | ---: | ---: | ---: |
| identity(1) | 14,002 | 169,942 | 1,664,708 |
| increment(0) | 43,164 | 18,699,503 | 23,085,482 |

Each run has 30 reports, all equal to 1. The implementation prioritizes a
small alphabet. A register holding n uses 2^(4n+4) copies of a 16-letter tile.
Even small programs can require impractically large queues. The formalized
encoder uses the upstream reversible transformation and its own register
order. The earlier experimental Python compiler is not part of the theorem.
Identical step counts across the two encoders are not expected.

## Provenance

* The benchmark for natural halting and single-word evaluation comes from
  [Trevor Cappallo, Hexagon 2612.00127v2](https://hexagonmath.org/2612.00127v2).
* The clock architecture and guarded update idea come from
  [UT6](https://esolangs.org/w/index.php?title=UT6&oldid=204544).
  The proof imports the Lean work of Lancelot de Ferrière (wraitii) from
  [tag-systems, commit 0368716](https://github.com/wraitii/tag-systems/tree/036871664d88f11c25dac57dd04065dcdbe771f2/lean).
  The two upstream files are fetched unmodified by `verify.py` and are
  not redistributed here. In particular the proof uses their finite
  difference identity, table lookup, `one_period`, and reversible
  counter-machine transformation with its reachability invariants.
  Their queue-repetition theorem is not used to deduce natural halting.
* The Tag13 files develop the three-pass simulation, guard implementation,
  cleanup, decoder and the new end-to-end reduction. This development was
  generated with AI assistance. Human mathematical review is welcome.
