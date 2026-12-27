# A six-letter 2-tag system with feedback from a unary register

Research note • 27 December 2026 • No claim of universality or priority

## A family motivated by the three-letter Collatz construction

For $r=3$ or $5$ let the six productions be

| Letter | a | b | c | d | e | f |
|---|---|---|---|---|---|---|
| Word | bc | a | $a^r$ | ef | d | dddd |

Write $W=ef$. Use $a^x W^y$ with $x,y\ge1$. The first three rules for $r=3$ are the familiar Collatz example of [De Mol](https://doi.org/10.1016/j.tcs.2007.10.020). The two blocks are out of phase. They interact through the parity of the actual queue length. These tables were designed separately from the random sample.

## Proposition 1. Exact return map

Two sweeps give another word $a^{x'}W^{y'}$ where

$$
(x',y') =
\begin{cases}
(r(x+1)/2-1,2y) & x\text{ odd},\\
(x/2-(y\bmod 2),\lceil y/2\rceil) & x\text{ even}.
\end{cases}
$$

**Proof.** If $x$ is odd, the first pass selects every f and has an odd cut. Its result is $(bc)^{(x+1)/2}d^{4y}$ with the first b removed. The next pass selects c's and half of the d's. Its odd cut removes one new a. If $x$ is even, the first image is $(bc)^{x/2}d^y$. The next pass selects b's and the ceiling half of the d's. A final cut removes one new a exactly when $y$ is odd. Both passes begin with at least two letters, and all productions are nonempty.

Equivalently let $z=y-1$. The odd branch sends $z$ to $2z+1$. The even branch sends it to $\lfloor z/2\rfloor$ and subtracts one extra unit from the first block precisely when the discarded bit is zero. Thus a bit of the second register can affect the first, although only ones can be pushed by this rule.

For $y=2^e$ the family is closed up to $x=0$. Odd $x$ increments $e$. Even $x$ with $e>0$ decrements it. Even $x$ with $e=0$ keeps it zero and replaces $x$ by $x/2-1$. This last branch implements a zero test with feedback. For $r=5$ the odd branch is $(5x+3)/2$.

## Proposition 2. Output and natural stopping on the two-block family

A total decoder recognises exactly

$$
aa(ef)^{2^{h+1}-1},\qquad h\ge0
$$

and returns $h$. Otherwise it returns no answer. On every two-block input with positive initial $x,y$, the computation either reports exactly once and subsequently stops at d, or runs forever with no report.

**Proof.** As long as $x>0$ there is a next return and neither pass can stop early. The only way to reach $x'=0$ is $x=2$, $y$ odd. A pure $W^m$ with $m$ even reduces to $W^{m/2}$ in two sweeps. A single $W$ becomes the singleton d in one step. If $m>1$ is odd, the next two sweeps give $W^{(m+1)/2}$ with its first letter removed. Such a cut power of exponent $n\ge2$ produces $d^{4n-1}$ and then the cut power of exponent $2n$. This is an infinite run. Hence termination requires and suffices that $y'=(y+1)/2$ be a power of two on entry to the pure tail, exactly the decoder test on the preceding boundary.

Inside the first sweep the first appended b persists until the sweep ends. The intermediate word contains d. During the second sweep at least one old d persists until the last old letter is consumed. Neither situation matches the decoder. The pure tail has no a's. This verifies uniqueness at individual steps. If the reported value is $h$, the remaining number of steps is $6\cdot 2^h-1$ by summing the two final sweeps and the halving tail.

For example $a^2(ef)^5$ enters $W^3$ and grows indefinitely. The [replay log](replay.txt) gives finite checks. The proof of divergence is the cut-power identity above.

## Proposition 3. Arbitrary finite control prefixes

For either $r$ and every positive $y$, any prescribed sequence of $t$ parities of $x$ occurs on an effectively constructed input. For a fixed requested prefix the initial $x$ is unique modulo $2^t$ among inputs lasting long enough.

**Proof.** If the first $i$ parities are prescribed, all $y$ values up to that point are fixed and the first coordinate has form $(Ax+B)/2^i$ in terms of initial $x$, with odd $A$. The next bit is therefore chosen uniquely by lifting modulo $2^{i+1}$. Taking the least final residue plus $3\cdot2^t$ keeps every intermediate coordinate positive since $x'\ge x/2-1$. This is implemented by compile_bits in [six.py](six.py).

## Proposition 4. A decidability test for the three-a production

For $r=3$, halting on the entire two-block input family is decidable.

**Proof.** While $x>0$ let $e=\nu_2(y)$ and $R=x/2^e$. On odd $x$, $R$ is multiplied by $(3x+1)/(4x)\le1$. For even $x$ and $e>0$ it is unchanged. On even $x$ with $e=0$ it falls by at least a factor of two or becomes zero. Reaching $R\le1$ with positive $x$ therefore guarantees survival. Indeed the only transition to zero requires $R=2$.

While $R>1$, an odd $x$ is at least three, so that step reduces $R$ by a factor at most $5/6$. No infinite sequence of unchanged-ratio steps is possible since each decreases $e$ by one. Thus in finite time either the survival test succeeds or $x=0$ and the tail is decidable by Proposition 2.

This result does not apply to arbitrary initial words. At $r=5$ the odd factor becomes $(5x+3)/(4x)>1$. For example $(1,1)$ starts at $R=1$ yet terminates via $(4,2),(2,1),(0,1)$. The failure of this test gives no undecidability conclusion.

## Proposition 5. Lifting known halting witnesses to any numerical answer

Suppose a run from $(x,2^e)$ reaches $x=0$. Count the $k$ earlier occurrences of even $x$ with $y=1$, excluding the transition to zero. For any target answer $h$, replace the initial second coordinate by

$$
2^e\left(1+2^k(2^{h+1}-2)\right).
$$

The first coordinate follows exactly the same path up to the final transition. The new answer is $h$.

**Proof.** Express the changed second coordinate as the original power of two times an odd factor $u$. A doubling or an exact halving leaves that factor unchanged. At each counted boundary the original value is one and the changed factor becomes $(u+1)/2$. The displayed initial factor stays odd through all $k$ substitutions, and finishes at $2^{h+1}-1$. Thus all branch choices and feedback bits agree, and the last observation has the required form.

The lift uses a known terminating path and its boundary count. It does not supply a total compiler for arbitrary source computations. Indeed the decidable $r=3$ case also has all output values, arbitrary finite branch prefixes and nonperiodic divergent inputs. These three features together do not suffice to establish universality on this input family.

## Open question

For $r=5$, what is the computability status of the set of positive $x$ for which the return map starting at $(x,1)$ reaches first coordinate zero? In particular, no classification of the unbounded continuation of the trajectory from $(5,1)$ is inferred from its first thousand returns. This question is about a specific input language. Even solving it negatively for universality would leave the full six-letter table to investigate.
