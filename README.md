# A ten-symbol 2-tag system simulating deterministic counter machines

**Nikita Miropolskiy** · [Paper, version 2](https://github.com/nikat/minimal-universal-computing-system/blob/8eafdbb7981d2a8e4ac71052a9a711ea25e92e72/papers/natural-halting/v2/Tag10.pdf) · [Main repository](https://github.com/nikat/minimal-universal-computing-system/tree/main) · [Metadata](formalization.yaml)

*Developed with GPT 6.3 Astra*

This branch contains the complete Lean project for the counter-machine simulation in section 8 of the paper. Its only dependency is Lean 4.37.1, including the standard library.

## What to check

Read [Challenge.lean](Challenge.lean) for the full mathematical statement. The queue is a finite list. A step deletes its first two letters and appends the production of the first. A queue with fewer than two letters has no successor.

- **`Tag10.alphabet_size`** proves that the list of ten letters covers the alphabet exactly once.
- **`Tag10.simulation`** proves two equivalences. A finite machine execution returns a value in the selected register exactly when the decoder reports that value at a unique time and the queue later halts at the singleton `e`. Absence of a finite output is equivalent to an infinite run with no reports. These statements quantify over every individual tag step.

The source machine has finitely many states, transitions and natural-valued registers. Each transition tests one register for zero or positivity, then changes each register by at most one. At every nonhalting configuration, exactly one transition must be enabled and no decrement may underflow. Ordinary single-register instructions fit this model. Complementary guards implement an unconditional transition. The halt state takes priority over any outgoing edge.

[Solution.lean](Solution.lean) supplies the only missing definition, `Tag10.encode`. It compiles the finite transition table and prepares a clock and an initial register layout. It receives the program, input and output register. It receives neither an answer nor a halting witness. The same encoder must satisfy both equivalences for all standard programs. The production table, decoder, source semantics and observations are fully specified in the Challenge.

## Proof guide

1. [Spec](Tag10/Spec.lean) gives the definitions used by the proof. [Cells](Tag10/Cells.lean), [Trace](Tag10/Trace.lean) and [Blocks](Tag10/Blocks.lean) connect calculations on sweeps to literal steps.
2. [Layout](Tag10/Layout.lean) and [Erase](Tag10/Erase.lean) track the readout and erasure. [Position](Tag10/Position.lean) and [Signal](Tag10/Signal.lean) assign control bits on a single periodic stream.
3. [Run](Tag10/Run.lean), [Gate](Tag10/Gate.lean) and [Round](Tag10/Round.lean) implement a program of guarded updates. [Final](Tag10/Final.lean), [Seed](Tag10/Seed.lean) and [Compile](Tag10/Compile.lean) supply the initial word and the final reporting phase.
4. [Routing](Tag10/Routing.lean) and [History](Tag10/History.lean) implement the source transitions with reversible control and two history registers. [Simulation](Tag10/Simulation.lean) accounts for finite runs and arbitrarily long silent prefixes. [Execution](Tag10/Execution.lean) relates the paths to individual time indices.

The [earlier formalization](https://github.com/nikat/minimal-universal-computing-system/tree/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag10) used external Lean files for the machine reduction. This version ports the queue proof and proves the reduction locally. It draws on the clock and reversible simulation ideas of [Lancelot de Ferrière](https://github.com/wraitii/tag-systems/tree/036871664d88f11c25dac57dd04065dcdbe771f2). The new encoder can produce different starting words.

The proof covers the counter-machine simulation used in Theorem 1. The paper also invokes classical universality of counter machines. This project does not formalize that result, a computability theory for acceptable numberings or the paper's lower bounds.

## Reproduce

With [elan](https://lean-lang.org/install/) installed, run the following from this directory.

```sh
lake build
```

[Examples.lean](Examples.lean) checks immediate halting, increment and an infinite loop for arbitrary initial values. The three expected `sorry` warnings in the Challenge mark two theorem statements and the encoder to be supplied. The solution imports no Challenge code and uses no placeholders. It prints the axiom dependencies of all three declarations.

On Linux with Python 3, bubblewrap and unprivileged user namespaces available, run the sandboxed comparison.

```sh
python3 scripts/verify.py
```

The script builds from a fresh copy of the sources. It uses [comparator.json](comparator.json) and adds the toolchain's NanoDa and con-ron checkers to a temporary configuration alongside Lean's kernel. For [Palomar](https://submit.palomar-registry.org/), use this branch's full commit SHA and the repository root as the project directory.

## License

© 2026 Nikita Miropolskiy. This project is licensed under [Creative Commons Attribution 4.0 International](LICENSE). See [formalization.yaml](formalization.yaml) for sources and the roles of ChatGPT and Codex.
