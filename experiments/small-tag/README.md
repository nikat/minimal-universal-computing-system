# Small ordinary 2-tag systems • experimental search

[Three-letter constructions and proofs](Three.md) · [Six-letter return map and proofs](Six.md)

Research snapshot, 27 December 2026. These are AI-assisted mathematical notes for review and reproducible finite checks. No general lower bound, formal verification or six-letter universality is claimed. The machine always deletes two letters and appends the fixed production of the first. Only length below two is terminal.

## What turned up

- A high-ranking four-letter table contained a closed three-letter subsystem. Its two lanes implement increment and replication. It multiplies independently encoded positive integers with a single observation and a fixed terminal b. A related three-letter family iterates any chosen nonerasing binary morphism a specified number of times.
- A separate six-letter construction couples a Collatz-type update to a unary register. It supports a zero test with feedback, arbitrary finite branch sequences and a single-word decoder. One variant has decidable halting on the two-block family despite passing these tests. The five-a variant has an open problem recorded in [Six.md](Six.md).
- A large transient is a poor filter by itself. Binary systems serve as controls in light of [De Mol's reachability result](https://doi.org/10.3233/FI-2010-257). The motivation for the arithmetic example is [De Mol's Collatz construction](https://doi.org/10.1016/j.tcs.2007.10.020). The separate [UT6 construction](https://esolangs.org/wiki/UT6) detects repetition. An exact repetition cannot be followed by natural stopping. We do not exclude other encodings.

## Two examples

The three-letter rules are `b → b`, `c → cd` and `d → cbdb`. Write $D=cbdb$. For positive integers $k,n$, the input $b^{3\cdot 2^k}D^n$ reaches $b(D^kbb)^n$. Counting the d's gives $kn$. The decoder reports exactly once and the queue stops at b. The first input is encoded exponentially. Starting from $D$ alone, the same table grows indefinitely.

The six-letter rules are `a → bc`, `b → a`, `c → aaaaa`, `d → ef`, `e → d` and `f → dddd`. The input $a^{15}(ef)^{1985}$ reports 5 at step 273,302 and stops at d at step 273,493. Constructing inputs for other outputs by the lifting argument requires information about a known terminating trajectory. A total compiler for arbitrary computations remains an open problem.

## Scan methodology

[scout.cpp](scout.cpp) enumerates nondecreasing production lengths and keeps the lexicographically first representative under permutations preserving those lengths. Thus all tables under each stated total length bound are counted up to renaming. The six-letter sample is separate, with replacement, using the exact generator and modulo operations in the source. It has no symmetry reduction.

| Size | Search space | Tables or draws | Monotone length, skipped | With both singleton and capped seeds |
|---|---|---:|---:|---:|
| [2](scan2.txt) | total length at most 12 | 49,216 | 32,856 | 15,774 |
| [3](scan3.txt) | total length at most 9 | 247,460 | 40,899 | 157,055 |
| [4](scan4.txt) | total length at most 7 | 100,185 | 5,606 | 22,373 |
| [6](scan6.txt) | 60,000 samples, each rule length 0–5 | 60,000 | 6,303 | 36,109 |

A nonincreasing length gives a finite reachable state space for each input. A nondecreasing length precludes subsequent natural stopping from any word of length at least two. The remaining scan uses all seeds of lengths 3 and 4 up to replacing the skipped letters. It stops a test at 4,096 steps or length 512. A cap is inconclusive. As a concrete example, for a → a, b → caa, c → cabab the input aac stops at 4,098 with peak 312 and singleton a.

The exact projected state consists of the subword at positions 0,2,4,… and the parity of the full length. At each step drop the first projected letter x, append the parity-selected subword of P(x) using the old parity, and toggle by the parity of the production length. The full length is twice the projected length minus the parity. This preserves future lengths and any terminal singleton. A checkpoint repeat in this projection certifies that a halt is impossible. It does not supply the full state to a decoder. Empty terminal words are excluded from singleton counts.

For tables with at least one singleton halt and one capped seed, the ranking is by the longest observed singleton run times its peak length, with deterministic tie breaks. Each file lists 30 rows. The ranking has no computability interpretation. The 120 listed witnesses are checked independently by literal simulation. Input reconstruction is in verify.py. The six-letter arithmetic table and its three-a variant were designed by hand outside the scan.

## Reproduction

Use C++17 and Python 3.10+ with assertions enabled. From this directory run

```sh
g++ -O3 -std=c++17 scout.cpp -o scout
for k in 2 3 4 6
do
    ./scout "$k" > "new-$k.txt"
    diff -u "scan$k.txt" "new-$k.txt"
done
g++ -O3 -std=c++17 replay.cpp -o replay
(
    for pair in "1 1" "3 125" "15 193" "15 1985" "2479 1" "2 5"
    do
        ./replay $pair 100000000
    done
) > new-replay.txt
diff -u replay.txt new-replay.txt
python3 verify.py > new-checks.txt && diff -u checks.txt new-checks.txt
python3 three.py > new-three.txt && diff -u three.txt new-three.txt
python3 morphism.py > new-morphism.txt && diff -u morphism.txt new-morphism.txt
```

[Literal C++ results](replay.txt) · [Arithmetic and scan cross-checks](checks.txt) · [Three-letter results](three.txt) · [Binary morphisms](morphism.txt)

The C++ run for (2,5) ends at a test budget. The mathematical escape proof in [Six.md](Six.md) is independent of this finite prefix. No bounds on the production lengths of arbitrary universal systems are assumed.
