# Writing NAND into Tag7 memory and using it in a second computation

Research note • 27 December 2026 • AI-assisted draft for review

**Main result.** Three independent input slots suffice for a halting computation of $\operatorname{NAND}(\operatorname{NAND}(i,j),k)$. A checkpoint between the gates consists of the standard memory cell for the first result and a suffix depending only on $k$. Omitting the command gives indefinite storage. A second construction allows an arbitrary finite tape and a prescribed number of full storage cycles. It implements any Boolean function on up to four stored bits as an internal control bit. Only the first construction claims a numerical answer and natural stopping for its entire input family.

All constructions use the [original Tag7 table and decoder](hybrid.py). The only operation is $xyw\mapsto wP(x)$ when at least two letters remain.

| Read | a | b | c | d | e | f | g |
|---|---|---|---|---|---|---|---|
| Append | bc | a | aaa | ef | dd | gg | faea |

## 1. Conventions

Write $C=ef$ and $D=faea$. All exponents and counts of $a$ refer to standalone tokens. Let $M$ be two sweeps. For total $a$ count $A$, put $p=A\bmod 2$ and $r=1+2p$. The lane $q$ of a token counts preceding standalone $a$ tokens modulo two. Use the [two-sweep lemma](README.md) on words starting with $a$. Concatenate the images and cut $p$ leading copies of $a$.

| Token | Lane 0 | Lane 1 |
|---|---|---|
| $a$ | $a^r$ | empty |
| $C$ | $C$ | $D$ |
| $D$ | $DC$ | $a^{2r}$ |

The decoder rejects every physical state strictly between successive $M$ boundaries. At a boundary it rejects any word containing $C$, containing no $D$, or having a $D$ on lane zero. We call this sufficient test **structural rejection**. A trailing run of $a$ tokens cannot invalidate it.

Recall the [memory construction](Interaction.md). Concatenate the blocks in bit order, with $E_0(s)=a^2 X(s)$ and $E_1(s)=aY(s)$.

| Bit | $X$ | $Y$ |
|---|---|---|
| 0 | $a^{24}D$ | $a^{12}DC$ |
| 1 | $a^9DCa^3$ | $a^7Da$ |

For nonempty $s$, $M(E_0(s))=E_1(s)$ and $M(E_1(s))=E_0(s)$. Each block has an even standalone count. The two prefixes set the incoming lanes to zero and one respectively. The table gives the stated identities block by block. All these memory words are silent.

A deterministic queue that repeats its entire word has a periodic future. To arrange a later read, we install a suffix in the initial word. During storage the memory prefix cycles exactly while the suffix evolves.

## 2. A writer with two independent input slots

| Bit | $L$ | $R$ |
|---|---|---|
| 0 | $a^3CDCDD$ | $a^9CaDa^7Ca^4Ca^{18}$ |
| 1 | $aD^3aD$ | $D^2a^3Da^5CaCa^2$ |

**Proposition.** With $b=1-ij$ we have $M^5(L_iR_j)=E_0(b)$, with no earlier numerical answer.

**Proof by finite substitution.** Applying the table four times gives the following trace of input parities for the five applications and the word immediately before the last one.

| $ij$ | Trace | $M^4$ | $M^5$ |
|---|---|---|---|
| 00, 01 | 01000 | $a^3D^2a^{11}Da^6$ | $a^{11}DCa^3$ |
| 10 | 10000 | $a^5D^3a^5Da^6$ | $a^{11}DCa^3$ |
| 11 | 10000 | $a^5D^3a^2D^3a^2D^3a^2DCa$ | $a^{26}D$ |

All four paths contain $C$ at times 0 through 3. The first two rows have a lane-zero $D$ at time 4, and the last row has $C$. The two final words alternate forever with their respective $E_1$ forms. [The checker](register.py) also verifies these transitions by literal deletion and append steps.

### How to check an appended block

Let $H_0=01000$ and $H_1=10000$. For a fixed trace $H$ and five incoming lanes $Q$, define $F_H(V,Q)=(V',Q')$ as follows. Pass the block $V$ through the five rows of the computation in order, using global bit $H_t$ and starting lane $Q_t$ at stage $t$. Record the outgoing lane of each stage in $Q'$. Apply no cut within the block, since the leading writer absorbs each cut. This defines a finite-state transducer that can also process a concatenation block by block.

If $F_{H_i}(V,H_i)=(V',H_i)$, the suffix contributes even parity before every one of the five applications. Indeed, the outgoing lane equals the incoming lane at each stage. Induction over stages proves that the provisional global trace is the actual one. Consequently

$$
M^5(L_iR_jV)=E_0(1-ij)V'.
$$

Structural rejection in the writer prefix guarantees silence throughout the write. This argument checks the effect of the suffix on the prefix as well as the effect of the prefix on the suffix.

## 3. A halting second NAND

**Proposition, finite certificate.** Choose one of the following suffixes $S_k$ before the run, independently of $i,j$. Each line is one token string, in order $k=0,1$.

```
aaaaDDaDDaaCDaDCDaCaaaaaCaDDaDDaCCCCCaDaa
aaaaaaaCDDDaDCaaCaDaDDaaaaaaCaCaaCaaCaaaaCDDDaaaaaaCaaDaaaCaCaaaaaaaaaaaCCaaDaCaaa
```

For either trace $H$, substitution gives $F_H(S_k,H)=(T_k,H)$ where

$$
T_0=a^{10}Ca^{14},\qquad T_1=a^7Da^3Ca^7DCCa^4D^2a^3.
$$

Thus the **entire** queue at time 5 is $E_0(b)T_k$. For a fixed $k$, inputs 00, 01 and 10 have merged into a single word. All remaining dependence on the first two inputs is confined to the cell. Literal step counts to this checkpoint can differ.

For the next three applications the suffix has even standalone count before each transition. The cell follows phases $0,1,0,1$ and all four checkpoints are silent. Direct application of the table gives the following complete states at time 8.

| $k$ | State |
|---|---|
| 0 | $E_1(b)a^3Ca^6$ |
| 1 | $E_1(b)a^5Da^4DCCDCCa^6$ |

Both suffixes now have odd count. This changes the global bit and starts the read. Iterating from the four possible states gives the first report at the indicated $M$ boundary, counted from the initial word.

| $b$ | $k$ | Boundary | Reporting word | Next pure length | Answer |
|---|---|---:|---|---:|---:|
| 0 | 0 | 16 | $a^5Da$ | 5 | 1 |
| 1 | 0 | 18 | $a^5Da$ | 5 | 1 |
| 0 | 1 | 12 | $a^5Da^7$ | 8 | 1 |
| 1 | 1 | 34 | $a^{11}D^3(a^6D^3)^3a^3$ | 40 | 0 |

The odd parts of 5, 8 and 40 are 5, 1 and 5. Each passes the decoder test that three times the odd part plus one is a power of two. The last reporting word starts with at least six copies of $a$, so the decoder counts zero preceding $D$ tokens. Each other word has one $D$ before any such separator. The pure lengths reach 1 by halving and the update $5\mapsto8$. No pure word reports.

The eight physical runs in [the log](register.txt) report once and halt at the single letter $a$ after 1,008 to 3,036 steps. The verifier checks all intermediate words for absence of earlier reports and independently replays the whole queue from step zero. No run depends on observing the checkpoints.

## 4. Writing alongside an arbitrary tape

**Theorem.** There are fixed blocks $B,W_0,W_1,Z$ such that for every finite bit string $s$, including the empty string,

$$
M^5(L_iR_j B W(s) Z)= E_0(b\,s\,1).
$$

Here $W(s)$ concatenates one independently selected block per bit. The final 1 is a fixed terminator. In isolation this stores the entire string forever.

```
B   aaaaaaaC
W0  CCCDaDDaCCCCCaDaCDaCDCDaCaaaaaCaaDaaa
W1  DDaaaaaCCaCaDaCaaaCaaaaDaDDDD
Z   DDaaaaaCCaCaDaCaaaCaaaaaaaaaDaaaaaaaCaa
```

**Proof.** For $i=0,1$ put $H=H_i$ and $Q=11001,01111$ respectively. The following eight finite identities are checked by the local table.

| Input | Incoming lanes | Output | Outgoing lanes |
|---|---|---|---|
| $B$ | $H$ | $a^2$ | $Q$ |
| $W_0$ | $Q$ | $a^{22}Da^2$ | $Q$ |
| $W_1$ | $Q$ | $a^7DCa^5$ | $Q$ |
| $Z$ | $Q$ | $a^7DCa^3$ | $H$ |

The leading $a^2$ followed by either loop output equals the corresponding $X$ block followed by $a^2$. Induction over $s$ leaves $a^2$ before the last output, completing $X(1)$. The outgoing vector returns to $H$, so Section 2 applies. This proves the unbounded statement using fixed finite identities.

## 5. Scheduling a read

**Delay theorem.** Choose any $t\ge 0$ full memory periods, a read depth $d\ge 0$ and an odd seed $0<h<2^{d+1}$. Take a positive integer $z$ satisfying

$$
z\equiv h\pmod{2^{d+1}},\qquad z\equiv0\pmod{3^{t+1}}.
$$

Such a number exists because the moduli are coprime. Append $a^N$ to the initial word of Section 4 with

$$
N=32\cdot4^t\frac{z}{3^{t+1}}.
$$

Then at time $5+2t$ the **exact** state is $E_0(b\,s\,1)a^z$. This is the first storage boundary at which the unary suffix flips the memory parity.

**Proof.** An even trailing run of length $n$ contributes $rn/2$ tokens regardless of its incoming lane and leaves the global bit unchanged. During the five write transitions the length is even before every step and each trace contains one 1. Thus the length becomes $3N/32$. Each remaining full storage period multiplies it by $3/4$. After $u$ periods the length is $4^{t-u}z/3^{t-u}$. For $u<t$ this is divisible by four, so both transitions preserve the memory prefix. At $u=t$ the length is odd. The write and storage phases are silent by structural rejection.

**Lifting lemma.** Starting at release, replacing $h$ by $z=h+2^{d+1}m$ leaves all marker positions and global bits unchanged through time $d$ relative to release. More precisely, after $j\le d+1$ applications the extra trailing length is

$$
2^{d+1-j}m\prod_{\ell<j}(1+2p_\ell).
$$

This follows by induction using the same even-run rule through the transition from $d$ to $d+1$. The final increment can be odd. The baseline trajectories used below stay nonterminal and structurally rejected through $d$. Thus these facts lift to every delay. The unary encoding can be very large.

## 6. Programmable internal Boolean control

**Finite computational result with an arbitrary-delay extension.** Let $x$ be the data bits in order, beginning with the newly written $b$. Use the fixed additional bits $g$ below. The release word is $E_0(xg)a^z$. Section 4 supplies the final 1 of $g$, so the blocks for the data are independent of the function selected by the seed. For each row every truth table occurs as the parity $p_d$ of the word after $d$ more applications of $M$.

| Data bits | $g$ | $d$ | Tables verified | Seed for NAND |
|---:|---|---:|---:|---:|
| 2 | 0101 | 7 | 16 | 89 |
| 3 | $0^6 1$ | 13 | 256 | 13221 |
| 4 | $0^{13} 1$ | 23 | 65536 | 975009 |

Here NAND means zero only on the all-ones input. The parity is an internal signal. On the very next application of $M$ every productive $a$ emits three copies for 1 or one copy for 0 before the cut. There is no extra parity sensor in the machine, and the numerical decoder is unchanged.

For two bits, the four digits of each function are in input order 00, 01, 10, 11.

| Function | Seed | Function | Seed |
|---|---:|---|---:|
| 0000 | 139 | 1000 | 49 |
| 0001 | 217 | 1001 | 91 |
| 0010 | 203 | 1010 | 241 |
| 0011 | 25 | 1011 | 155 |
| 0100 | 27 | 1100 | 153 |
| 0101 | 113 | 1101 | 75 |
| 0110 | 219 | 1110 | 89 |
| 0111 | 177 | 1111 | 11 |

**A visible consequence of binary NAND.** At seed 89 the four standalone counts at time 7 are $167,1343,467,140$. At time 8 the lengths of the final runs of standalone $a$ are $186,1392,555,35$. The first release parity is odd, so the increment in the lifting lemma at time 8 is divisible by three. For every delay, the final run at time 8 therefore has length divisible by three exactly when the NAND result is 1. This is a property of the physical computation written in token form. It does not change the decoder.

**How the finite checks work.** [register.py](register.py) enumerates the 128 odd two-bit program seeds, then checks each selected seed and every input by physical steps. [lookup.cpp](lookup.cpp) constructs witnesses for three and four data bits with two separate calculations.

1. The search records each marker at the number $x$ of preceding standalone tokens $a$. With $e$ earlier lane-one $D$ tokens, its output position before any local emission is $r(\lceil x/2\rceil+2e)-p$. The search shares computations for seed prefixes using the lifting lemma. Branches that exceed the array or length bounds may be discarded. Only positive witnesses are used.
2. For every resulting truth table and every input, the verifier starts again from the full seed. It stores consecutive gap lengths between markers, applies the table directly, checks nontermination and structural rejection at each boundary through $d$, and compares the last parity to the requested bit. These checks require at most 320 markers and $10^{12}$ standalone tokens per accepted word. The code fails if an accepted witness exceeds either bound. All counts use signed 64-bit arithmetic. The largest seed-weight multiplier is at most $3^{23}$.

This covers $256\cdot8+65536\cdot16=1,050,624$ checks of individual input and program pairs in the second calculation. The finite coverage is computational evidence backed by executable certificates. The lift from a verified seed to every delay is mathematical.

## 7. Reproduction and limits

Run in this directory with Python 3.10 or later, assertions enabled, and a C++17 compiler.

```sh
python3 register.py > actual-register.txt
diff -u register.txt actual-register.txt
python3 synthesize.py
c++ -std=c++17 -O3 lookup.cpp -o lookup
./lookup > actual-lookup.txt
diff -u lookup.txt actual-lookup.txt
./lookup --dump > programs.txt
```

The dump columns are arity, truth-table mask and odd seed. The bit for the all-zero input is the most significant bit of the fixed-width mask. For example, mask 65534 at arity four selects NAND. [Expected Python output](register.txt) and [expected C++ output](lookup.txt) are included.

[The synthesis script](synthesize.py) recovers the writer by matching forward prefix paths and backward suffix paths under equal-weight row traces. For each target $T_k$ it then finds a common preimage by a coupled breadth-first search. It bounds the difference between the two output lengths by three tokens. The targets, loop blocks and guards are supplied witnesses. There is no minimality claim for any bound or word.

The numerical construction consumes the stored bit. The delayed construction preserves the entire tape until release, after which its contents can change. The next open problem is to map the internal control bit back to a canonical cell while preserving independent data for a later operation. These constructions do not establish reusable arbitrary-depth circuits, universality, or a lower bound on the alphabet. The proofs and checks have not been formalized in Lean.
