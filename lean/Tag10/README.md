# Tag10 · one report followed by natural halting

[Paper v2](../../papers/natural-halting/v2/README.md) · [Build and verification](../README.md) · [Experiments](../../experiments/tag10/README.md)

## What to check

Read [Challenge.lean](../../Challenge.lean) for the full mathematical statement. The queue is a finite list. A step deletes its first two letters and appends the production of the first. A queue with fewer than two letters has no successor.

- **`Tag10.alphabet_size`** proves that the list of ten letters covers the alphabet exactly once.
- **`Tag10.simulation`** proves two equivalences. A finite machine execution returns a value in the selected register exactly when the decoder reports that value at a unique time and the queue later halts at the singleton `e`. Absence of a finite output is equivalent to an infinite run with no reports. These statements quantify over every individual tag step.

The source machine has finitely many states, transitions and natural-valued registers. Each transition tests one register for zero or positivity, then changes each register by at most one. At every nonhalting configuration, exactly one transition must be enabled and no decrement may underflow. Ordinary single-register instructions fit this model. Complementary guards implement an unconditional transition. The halt state takes priority over any outgoing edge.

[Solution.lean](../../Solution.lean) supplies the only missing definition, `Tag10.encode`. It compiles the finite transition table and prepares a clock and an initial register layout. It receives the program, input and output register. It receives neither an answer nor a halting witness. The same encoder must satisfy both equivalences for all standard programs. The production table, decoder, source semantics and observations are fully specified in the Challenge.

## Proof guide

1. [Spec](Spec.lean) gives the definitions used by the proof. [Cells](Cells.lean), [Trace](Trace.lean) and [Blocks](Blocks.lean) connect calculations on sweeps to literal steps.
2. [Layout](Layout.lean) and [Erase](Erase.lean) track the readout and erasure. [Position](Position.lean) and [Signal](Signal.lean) assign control bits on a single periodic stream.
3. [Run](Run.lean), [Gate](Gate.lean) and [Round](Round.lean) implement a program of guarded updates. [Final](Final.lean), [Seed](Seed.lean) and [Compile](Compile.lean) supply the initial word and the final reporting phase.
4. [Routing](Routing.lean) and [History](History.lean) implement the source transitions with reversible control and two history registers. [Simulation](Simulation.lean) accounts for finite runs and arbitrarily long silent prefixes. [Execution](Execution.lean) relates the paths to individual time indices.

The [earlier formalization](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10) used external Lean files for the machine reduction. This version ports the queue proof and proves the reduction locally. It draws on the clock and reversible simulation ideas of [Lancelot de Ferrière](https://github.com/wraitii/tag-systems/tree/036871664d88f11c25dac57dd04065dcdbe771f2). The new encoder can produce different starting words.

The proof covers the counter-machine simulation used in Theorem 1. The paper also invokes classical universality of counter machines. This project does not formalize that result, a computability theory for acceptable numberings or the paper's lower bounds.
