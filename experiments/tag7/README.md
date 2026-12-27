# A seven-letter 2-tag experiment without a separate clock

Research note, 27 December 2026 • AI-assisted mathematical draft for review

[Interacting D blocks, binary storage and NAND](Interaction.md) · [Writing NAND into memory and reading it back](Register.md)

**Status.** A fixed table with a closed two-sweep description, arithmetic feedback, a reusable return and natural halting on specified inputs. Universality remains open. All results below concern the specified table and input languages. There is no proof of an improved general alphabet bound.

| Read | a | b | c | d | e | f | g |
|---|---|---|---|---|---|---|---|
| Append | bc | a | aaa | ef | dd | gg | faea |

A step takes $xyw$ to $wP(x)$. Exactly the words of length below two are terminal. No run requires a phase register, a change of productions or a test for repetition. The construction combines [increment and replication](../small-tag/Three.md) with [a Collatz-type arithmetic block](../small-tag/Six.md). The prefix lengths can encode a finite schedule, as in the multiplier below. There is no separate periodic clock subsystem.

## 1. A closed description of the computation

Use the tokens $a,C=ef,D=faea$. Uppercase letters are abbreviations for words. Token strings expand uniquely and are uniquely parsable since their initial letters differ. Counts of a below refer to standalone tokens, excluding the two letters inside D.

**Lemma.** Consider any token string beginning with a, other than the singleton a. Let $A$ be the number of a tokens, $p=A\bmod2$, and $r=1+2p$. For each token let $q$ be the parity of the number of preceding a tokens. Two sweeps have the effect of concatenating the rows below in order and removing $p$ initial a's from the result.

| Token | $q=0$ | $q=1$ |
|---|---|---|
| a | $a^r$ | empty |
| C | C | D |
| D | DC | $a^{2r}$ |

**Proof.** Positions start at zero. A sweep over an odd word removes the first letter of the concatenated productions, since the last unpaired old letter consumes it. Every rule is nonempty. Both C and D have even length. On the first sweep the two choices for C give dd and gg. For D they give ggdd and bcbc. A selected a gives bc. All these images are even before the cut, so the second sweep selects a common lane $p$ throughout. It selects b or c in every bc pair, giving $a^r$. Identical pairs dd and gg produce C and D on either lane. The second cut again has size $p$. The leading a supplies a full bc before cutting. For odd input there is at least one further productive selection, so the second sweep is legal. The result still begins with a since $r-p\ge1$. This proves closure up to the singleton a.

In particular $DC^m$ gives $DC^{m+1}$ on lane zero and $a^{2r}D^m$ on lane one before the global cut. The length stored in a block becomes a number of copies. In turn, the positions of these copies determine where new a tokens appear and thus alter later lanes. On pure a words the two sweeps give the usual accelerated Collatz update, a special case of [De Mol's three-letter system](https://doi.org/10.1016/j.tcs.2007.10.020). None of the halting proofs assumes the Collatz conjecture.

## 2. A single-word decoder

Reject words containing b, c, d or g. Parse the remaining word into tokens, rejecting malformed words. Require a leading a, at least one D, no C, and lane one at every D. Write $B$ for the number of D tokens. The next pair of sweeps then gives a pure a word of length

$$
N=(1+2p)(\lceil A/2\rceil+2B)-p.
$$

Let $v$ be the odd part of $N$. Require $3v+1$ to be a power of two. Every rejection returns no answer. If the token word is $a^A D$ with odd $A$, return $|A-26|$. Otherwise count D tokens before the first six consecutive a tokens, counting all D's when this separator is absent.

**Lemma.** On the input language of Section 1 every report is unique and followed by natural halting at a. During the first sweep the first appended bc keeps a forbidden letter present until the sweep ends. During the second sweep every remaining old letter belongs to the forbidden set. Thus reports can occur only at boundaries. After a report all C and D disappear. Halving the pure length reaches $v$, which is either one or reaches a power of two on the next Collatz update. The rest is halving. This sufficient test deliberately ignores other possible halting paths. There is no claim that all halting inputs produce a report.

## 3. Reuse of an arithmetic result

**Proposition.** If $x\equiv2\pmod4$, four sweeps implement

$$
a^xD \longrightarrow^* a^{x/2}DC
\longrightarrow^* a^{(3x+26)/4}D.
$$

The first pair follows the even row. In the second pair the prefix is odd, D becomes six a's and C becomes D. The odd cut removes one a. The new length therefore satisfies $x'-26=3(x-26)/4$. At $x=26$ this is an exact silent return. Direct replay gives 50 literal steps. The same multiset of letters in $a^2 D a^{24}$ instead reports 2 at step 128 and stops at a at step 178. These particular step counts are computational checks.

**Proposition.** For every $t\ge0$ there is an effective input making exactly $t$ such successive returns and then reporting and halting. Choose $j\ge7$ with $2^j\equiv91\bmod 3^{t+1}$. Put

$$
u=(2^j-91)/3^{t+1},\qquad x_0=26+4^t u.
$$

Such a $j$ exists because 2 generates the units modulo $3^m$. To see this directly, 2 has order two modulo 3 and $4-1$ is divisible by exactly one factor of 3. Cubing a number $1+3^h z$ with $h\ge1$ and $3\nmid z$ increases that valuation by exactly one by the binomial expansion. Thus the order is $2\cdot3^{m-1}$, the size of the unit group. The target 91 is a unit.

The positive integer $u$ is odd. After $i\le t$ returns the prefix is $26+4^{t-i}3^i u$. It has residue two modulo four for $i<t$, then becomes odd. No earlier state reports since the return starts on lane zero at D and its intermediate state contains C. At $i=t$ the decoder returns $3^t u$. The next pure length is $(3x_t+13)/2=2^{j-1}$, so the test passes and halving finishes. Input sizes can be enormous.

**Limitation.** Within this return pattern the exponent of 2 dividing $x-26$ drops by two per return unless $x=26$. The formula alone cannot provide an arbitrary reusable program. This is a concrete reason to investigate configurations with more than one interacting block.

## 4. A family computing multiplication

For $k,n\ge1$ choose the least powers of two $M>n$ with $M\ge4$ and $K>k+1$. Let $s=M(K-1-k)>0$. Use the token input

$$
a^{2^k}D^n a^{8\cdot2^k}D^{M-n} C^s a^{(4M-9)2^k}.
$$

The padding uses dyadic widths and shifts. The first operand has exponential encoding cost. In the first $k$ pairs of sweeps all a runs are even, so each halves and each D acquires one additional C on its right. Now the prefix is one, the middle run eight and the trailing run $4M-9$. Their total is $4M$. Consequently $p=0$, and every C and D is on lane one. One further pair gives

$$
a(a^2 D^k)^n a^4(a^2 D^k)^{M-n}D^s a^{2M-5}.
$$

Here $A=4M$ and $B=Mk+s=M(K-1)$. Every D is on lane one. The next pure length is $2MK$, a power of two. The initial run has three a's, and the first run of six a's separates the first $n$ groups from the padding. Thus the decoder counts exactly $kn$ D tokens and halting follows. Earlier pairs cannot report because the first D is on lane zero or C is present. This multiplication uses a finite countdown. It demonstrates the local operations independently of the feedback family in Section 3.

## 5. Reproduction

Run the following in this directory using Python 3.10 or newer with assertions enabled.

    python3 verify.py > actual.txt
    diff -u checks.txt actual.txt

[Table, encoder, decoder and simulators](hybrid.py) · [Tests](verify.py) · [Recorded results](checks.txt)

The tests compare 9,840 token words against physical sweeps, replay 128 multiplications with observation at every step and check 500 affine returns. The cached count of forbidden letters only skips known negative observations and never changes the queue. The larger parametric return examples use arithmetic checks, with literal replays only for the small inputs. No full universal interpreter, formal proof or independent review is claimed.
