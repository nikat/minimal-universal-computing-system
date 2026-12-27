# Interaction, storage and Boolean gates in the seven-letter table

Research note • 27 December 2026 • Unchanged table and decoder from [the construction](README.md)

**Status.** The storage classification and branch formulas below are mathematical arguments. The finite truth tables are also checked by literal simulation. There is no compiler for arbitrary circuits or universal computation here. The search did not establish a general obstruction to universality.

## 1. Dynamics

Use $C=ef$, $D=faea$, writing a separately as a token. All inputs below start with an a token. Let $M$ denote two ordinary sweeps. For a token word with $A$ standalone a's, let $p=A\bmod 2$ and $r=1+2p$. The local lane $q$ is the parity of the number of preceding standalone a's. By the [two-sweep lemma](README.md), apply the following rules in order and delete the first $p$ letters of the concatenation.

| Token | Lane 0 | Lane 1 |
|---|---|---|
| a | $a^r$ | empty |
| C | C | D |
| D | DC | $a^{2r}$ |

The incoming a is always productive. The two passes have disjoint physical alphabets, so the existing decoder cannot report strictly between consecutive token states.

## 2. Binary storage and classification

Define two encodings of a bit string $s$ by substitution and concatenation.

$$
E_0(s)=a^2 X(s),\qquad E_1(s)=a Y(s).
$$

| Bit | X | Y |
|---|---|---|
| 0 | $a^{24}D$ | $a^{12}DC$ |
| 1 | $a^9DCa^3$ | $a^7Da$ |

**Theorem.** In the token language beginning with a, the nonterminal solutions of $M^2(w)=w$ are exactly $E_0(s),E_1(s)$ for nonempty bit strings $s$. All are silent. The exponent two here means four full sweeps. The result says nothing about longer periods or arbitrary physical words.

**Construction.** Each X block has an even a count and receives lane zero in phase zero. The leading aa gives a, and the two X blocks produce their respective Y blocks. Each Y block receives lane one in phase one. The leading a gives aa after the cut. The two Y blocks give the corresponding X blocks. In particular the two halves of a DC pair can exchange roles as the surviving marker. The decoder rejects any C and rejects a D on lane zero. These conditions cover both phases, including strings consisting of just one kind of bit.

**Why the list is exhaustive.** Track only C and D occurrences in a repeating pair of token words. Every marker has exactly one parent at the previous time, since a never generates a marker. The parent map over two steps is weakly order preserving on a finite ordered set. Its only cycles are fixed points. Thus the markers with descendants arbitrarily far in the future (the persistent lines) return to their own ranks after two steps. Equivalently, iterate the parent map backwards from any marker. It eventually reaches such a line. There is at least one line if any marker exists.

A line cannot be D at both times. It would always give DC, leaving a new C immediately to its right at every step. All these C's receive the same zero lane as the D and survive, contradicting periodicity. A line that is always C contributes only C. A line that alternates D and C produces DC on its D step. The adjacent D sibling of its C receives the same lane one on the next step and disappears. These exhaust all markers, since tracing parents must reach a persistent line. Thus at each time the marker groups are a lone C, a lone D or an adjacent DC.

Two odd phases are impossible because the standalone a count would strictly increase at each step. For two even phases take the first group. A permanent C would require its positive prefix length to halve twice and return. For an alternating line choose its lone D phase, and let $x$ be its prefix length. This is even with $x/2$ odd. Return requires $x=x/4+5/2$, with no integral solution. With no markers at all the pure a update has no nonterminal two-step return, by the same parity cases or direct substitution.

Choose phase zero even and phase one odd. Let $i,j$ count the preceding lone D and DC groups in phase zero. Let $x,y$ count standalone a's before the persistent marker itself in the two phases. Let $b$ indicate a DC group in phase zero and $c$ indicate a lone D. Then

$$
y=(x+b)/2+2(j+b),\qquad
x=3(y+c)/2+6(i+c)-1 .
$$

Here $x\bmod2=b$, $y\bmod2=c$. The terms with $b,c$ include the sibling before the marker when it lies in DC. Substituting gives

$$
x=24i+12j+15b+30c-4.
$$

A permanent C would have $x=24i+12j-4$. This is negative for the first group. For the first permanent C later on, the preceding marker would have position $24i+12j+2$ or $24i+12j-1$, both larger, which is impossible. The remaining coordinates are exactly those of X. Finally if there are $I,J$ groups of each type, the total a counts satisfy $A_1=A_0/2+2J$ and $A_0=3(A_1+1)/2+6I-1$. Thus $A_0=24I+12J+2$, fixing the last gap as well. This proves the claim.

## 3. A synchronized two-input branch

For an integer $h\ge2$ concatenate two independently chosen blocks $U_i V_j$.

| Bit | U | V |
|---|---|---|
| 0 | $a^{10}D a^{4h-4}$ | $aD a^{2h-1}$ |
| 1 | $a^3$ | $a^{2h-1}D a$ |

**Proposition.** One application of $M$ gives exactly two possible words, with identical letter counts.

$$
M(U_i V_j)=
\begin{cases}
a^5 DC a^{3h} & ij=0,\\
a^{3h+2}DC a^3 & ij=1.
\end{cases}
$$

For $i=0$ both V choices contribute $a^{h+2}$ and U contributes $a^5DC a^{2h-2}$. For $i=1$ the global parity is odd. The prefix contributes five a's after the cut. The D in V receives lane zero and becomes DC. The other a's give the two displayed positions.

**At $h=3$** the second word is $E_0(1)$, with a silent exact return. The first goes to $a^5 D a^4$, reports 1 and gives $a^{20}$, then halts at a. This recognises the three true NAND cases by natural stopping. No numerical zero is returned on the fourth input.

**At $h=5$** the next application of $M$ yields $a^5Da^7$ or $a^{11}Da$. The unchanged decoder counts one D before the six-a separator in the first case and zero in the second. Both go to $a^8$ and halt at a. Earlier states have a C or a D on lane zero. The synchronization concerns sweeps, not literal time.

| Inputs | Output | Report step | Halt step |
|---|---:|---:|---:|
| 00, 01 | 1 | 70 | 100 |
| 10 | 1 | 44 | 74 |
| 11 | 0 | 44 | 74 |

A separate bounded search yielded a NAND with all four inputs of length 23 and identical letter counts. Its initial word is $aL_iR_j$ with $L_0=DaCaD,L_1=DDCaa,R_0=CCaDa,R_1=aCCaD$. The response times differ. See [the literal log](interaction.txt).

## 4. Adding a third input

A finite search found the suffix $S_0=aDaCDaaD$, $S_1=\varepsilon$. The input $U_iV_jS_k$ at $h=5$ computes $k(1-ij)$ with a numerical answer and natural stopping in all eight cases. Both suffixes have even a count, so the complete first branch word from Section 3 occurs as a prefix after two sweeps. The rest of the state can depend on $i$ as well as $k$. With the nonempty suffix the outcomes are 0 at step 206 followed by halting at 430 for $i=0$, and 0 at step 178 followed by halting at 348 for $i=1$. This is a finite truth table, not a proof that independent gates can be cascaded.

At $h=13$ a further search produced three selectable operations with the same left and right input encodings. Appending DDCCD gives constant 0, aaCDaDa gives NAND, and aCaCDaDa gives constant 1. All 12 runs report once and halt at a. In particular, use aCaCDaDa for a third bit of zero and aaCDaDa for one. The result is three-input NAND, $1-ijk$. The selection is part of the initial word, with no intervention during execution.

## 5. A limitation on composable gates

**Rectangle lemma.** Consider four token inputs $L_i R_j$ where each left factor starts with a. Assume all four have at least $T$ applications of $M$. Suppose the sequences of total a parities before each application agree for 00, 01 and 10. Then they also agree for 11 and at each time up to $T$ the four words factor as $L'_iR'_j$. In particular, if 00, 01 and 10 give the very same token word at time $T$, so must 11.

**Proof.** Induct on the number of applications. Under the current factorization the total parity has the form $l_i\mathbin{\oplus} r_j$ for the two factor parities. Equality on three corners forces both left parities to agree, both right parities to agree, and equality on the fourth corner. Thus the global parameter is common and the right factor sees the same incoming lane in each row. The cut always occurs within the left image since the initial a contributes at least one a after cutting. Each factor therefore evolves independently, proving the next factorization. Left and right cancellation of equal words now give the last assertion.

This excludes a particular way of building NAND with an identical parity schedule. The synchronized construction evades the obstruction by using different initial parities in the two rows. There is no obstruction here to a decoder assigning equal numerical answers to distinct output words.

## 6. What remains

The $h=5$ outputs merge into the same pure word after one further application of $M$. The two storage phases also preserve the written string indefinitely in isolation. A useful next target is a transformation that writes a branch result into a cell and later reads that cell while preserving the other cells. Its correctness must be proved in context because the total parity is shared by the whole queue. These results provide neither a general encoder for partial computable functions nor an impossibility theorem for this table.

Run the following in this directory with Python 3.10 or newer and assertions enabled.

    python3 interaction.py > actual-interaction.txt
    diff -u interaction.txt actual-interaction.txt

[Source](interaction.py) · [Expected log](interaction.txt) · [Original table and decoder](hybrid.py)

The code reproduces the bounded equal-composition NAND search, checks the parametric branch on 396 inputs, tests all 1,022 nonempty binary memories through nine bits by literal steps in both phases, and enumerates 88,572 starting token words of lengths 2 through 11 for a check of the return classification. These finite tests are separate from the unbounded arguments above.
