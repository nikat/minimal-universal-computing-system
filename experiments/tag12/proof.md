# How Tag12 simulates a counter machine

[Table and examples](README.md) · [Implementation](tag12.py) · [Finite checks](verify.py)

**Claim.** The fixed table in the [README](README.md#the-table) admits a computable encoder for standard deterministic counter machines and a fixed single-word decoder. If the source halts with output $r$, the decoder reports $r$ at least once, never reports a different value, and the queue halts at `e` strictly after its first report. If the source diverges, the queue runs forever without a report.

The [Lean development](https://github.com/nikat/minimal-universal-computing-system/blob/489a3de1283cdcf0059202e9a7647d4dc225ad60/lean/Tag12/README.md) formalizes this argument for both direct and short inputs. It uses the counter-machine reduction of [Tag13, Section 5](../../papers/natural-halting/v1/Tag13.pdf). The new parts are the clock identities, the paired memory update, the zero-bias schedule and the checks inside each physical sweep.

## 1. Three sweeps

Let $P$ denote the table. Number the letters of $w$ from zero. The projection $F_u(w)$ concatenates the productions at positions of parity $u$. Thus

$$
F_u(AB)=F_u(A)F_{u\oplus (|A|\bmod 2)}(B).
$$

A sweep consumes all letters present at its start. Let $\mathrm{cut}_u$ remove the first $u$ letters. If an odd last old letter can pair with a letter produced earlier in the sweep, the actual queue evolves by

$$
\mathrm{cut}_u(w)\longrightarrow \mathrm{cut}_{u\oplus (|w|\bmod 2)}(F_u(w)).
$$

Indeed, the old letters are consumed in pairs and an unpaired last letter consumes the first new one. Section 6 checks availability of that partner. A command comprises three sweeps. Write $u,p,k$ for their respective input parities at a given block. These bits describe positions in the queue.

## 2. Local identities

For a bit $x$ define $D(x)=P(G)e^x$, $I(x)=e^x P(H)$, and put $W=P(t)$. Both cells have length $12+x$ and transmit $u\oplus x$ in the first sweep. Set $q=u$ for $D$ and $q=u\oplus x$ for $I$. The optional `e` produces nothing, and in the second type it shifts the position of the core.

| Cell | $q$ | First projection | Second at $p=0$ | Second at $p=1$ |
| --- | --- | --- | --- | --- |
| D | 0 | `zydzzzydzzzydzzz` | `eGezeeGe` | `zeeGezee` |
| D | 1 | `zydzzezydzzzydzzez` | `eGeeGeze` | `zezeeGee` |
| I | 0 | `zzzyizyizyiz` | `eeHzeH` | `ezeHze` |
| I | 1 | `ezyizyizeyiz` | `zeHH` | `eHzeze` |

The first and second projections have even length. Applying $F_k$ to the last two columns gives, for either cell type $C$,

$$
F_k(F_p(F_u(C(x))))=
\begin{cases}
e^{1+q} & (p,k)=(1,0),\\
C(q\oplus k) & \text{otherwise}.
\end{cases}
$$

The exponent $1+q$ uses ordinary addition. The common correction $k$ in the other three cases makes it possible to omit `v`.

| Data and first parity | First projection | Second at $p=0$ | Second at $p=1$ |
| --- | --- | --- | --- |
| $W$, 0 | `bzbbbzbb` | `tttt` | `etet` |
| $WW$, 1 | `bebbeb` | `tt` | `tt` |
| $W$, 1 | `beb` | `tt` | ε |

A counter of exponent $E$ contains $2^E$ tiles. On parity zero each tile doubles, except that it vanishes for $(p,k)=(1,0)$. On parity one each pair becomes a single tile. A decrement at $E=0$ is called an underflow. Only this case flips the second parity. Its singleton survives for $p=0$ and vanishes for $p=1$. All second projections have even length. Hence $k$ is constant in the third sweep and becomes the input to the next command.

## 3. A programmable clock

For an $L$-periodic bit stream $m$ on the integers, with $L$ a power of two, put $\Delta m(t)=m(t)\oplus m(t-1)$. If $S$ shifts back by one, then $(1+S)^L=1+S^L$ over the binary field. Thus $\Delta^L m=0$.

Given a list of bits of length $d$ such that $\Delta^d m=0$, define

$$
\begin{aligned}
C(m,t,[]) &= \varepsilon,\\
C(m,t,x::\sigma) &= D(x)\,C(\Delta m,t,\sigma)\,I(x\oplus m(t-1)).
\end{aligned}
$$

Initially the list is all zero, $t=0$ and $d=L$. The right-hand cells use the successive differences at time $-1$ in reverse nesting order.

**Invariant.** The clock transmits $u\oplus m(t)$. In a live command it becomes a clock for the same mask at $t+1$ with an updated list. In the erasing case it leaves only `e` letters with total parity $m(t+1)$.

Induct on the list. The empty case has zero mask. For the outer pair the three contributions to the change of parity are $x$, $\Delta m(t)$ and $x\oplus m(t-1)$, with XOR equal to $m(t)$. Thus the local $q$ bits of the outer cells are $u$ and $u\oplus m(t)$. Their new bits are

$$
u\oplus k,\qquad u\oplus m(t)\oplus k.
$$

Their XOR is $m(t)$, exactly the relation required at $t+1$. The inner list updates by induction with input $u\oplus x$. The parities $p,k$ are common throughout this clock. When erased, the outer pair leaves $1+u$ and $1+(u\oplus m(t))$ letters. The parity of their sum is $m(t)$. Adding the inner residue of parity $\Delta m(t+1)$ gives $m(t+1)$.

For column bits $f_j(t)$ put $f_0=0$ and place a clock with mask $m_j=f_{j-1}\oplus f_j$ immediately before counter $j$. The counters have even length, so the parity at counter $j$ is $s_j=u\oplus f_j$, where $u$ now denotes the initial parity of the command. A zero requests an increase and a one requests a decrease. The second sweep starts at $p_0=s_T$ for the last counter $T$. Each underflow toggles this parity and the final value is $k$.

## 4. A six-command guard

An ordinary register $r$ starts at exponent $4r$. The last counter $T$ is managed separately. A gate $G(X,\delta)$ preserves the tested register $X$ and adds $[X=0]\delta_j$ to each other ordinary register. Each change lies in $\{-1,0,1\}$. A firing decrement requires a positive target. Start the guard with $u=1$.

| Column | Six bits $f$ | Signs if $X>0$ | Signs if $X=0$ |
| --- | --- | --- | --- |
| Tested $X$ | `000011` | `-+-++-` | `----+-` |
| Change −1 | `100001` | `++-+--` | `+-----` |
| Change 0 | `111001` | `+-++--` | `+++---` |
| Change +1 or $T$ | `111111` | `+-+-+-` | `+++++-` |

For $X>0$ the inputs are `101010`. The tested exponent starts at least at four. All other columns have nonnegative partial sums, even for a nonfiring decrement at zero. No underflow occurs, all net changes are zero, and the final parity is one.

For $X=0$ the inputs are `111110`. Only $X$ underflows in each of the first four commands. Each time $p_0=0$, its singleton is restored, and $k=1$. The two remaining signs restore $X$ without underflow. A firing decrement starts at exponent at least four and the initial plus precedes the five minuses. The net changes are $4\delta_j$ and $+4$ at $T$. The final parity is again one. In either branch a passive register stays within three of its original exponent at every command boundary.

## 5. One period and the final command

The order is marker $M$, output $O$, spare $Y$, remaining source registers, then $T$. Initially $M=Y=E_T=0$ and $u=1$. The physical input removes the first letter of the virtual word. Let $A$ denote four commands with column `0000` at $T$ and `1010` elsewhere. They subtract four from $E_T$ and alternate increases and decreases elsewhere while keeping $u=1$.

For each source gate use 32 commands,

$$
G(X,\delta+Y),\quad G(Y,0),\quad A,\quad G(Y,0),\quad G(X,-Y),\quad A.
$$

Here $+Y$ denotes an extra unit increase of $Y$. The two outer guards fire when $X=0$, the two inner guards otherwise. Exactly one guard fires before each $A$. Thus $Y$ and $E_T$ return to zero and the requested change takes effect.

Let $Q$ be the halt flag, zero at halt. After the gate list use 38 commands,

$$
G(Q,+M+Y),\quad G(Y,0),\quad A,\quad G(Y,0),\quad G(Y,0),\quad G(Q,-Y),\quad A.
$$

This leaves $(M,Y,E_T)=(1,0,0)$ at halt and $(0,0,4)$ otherwise. Append six commands with column `100010` at each ordinary register and `011000` at $T$. On continuation the six inputs are `110111`. The ordinary exponents alternate plus and minus and $E_T$ takes values $3,4,3,2,1,0$. The final parity is one. For $g$ gates, pad the $32g+44$ commands to the next strictly larger power of two with all-one pairs. Each pair increases all exponents once and decreases them once.

At halt the first of the six commands increases all ordinary counters and attempts to decrease the singleton $T$. Consequently $p_0=1$ and $k=0$. The singleton disappears and all earlier counters and clock cores are erased. The XOR of the clock residue parities is the last column bit of the next command by telescoping. That bit is the second digit of `011000`, namely one. There is no final cut. The odd residue loses pairs until exactly `e` remains.

## 6. Observation at every physical step

The decoder is silent if any of `i d H G b t` occurs. Otherwise count `a` letters and close a group at each `D` or `I`. Ignore empty groups and any unfinished group. The first two nonempty closed groups must have sizes $128$ and $2^{4r+3}$ for an integer $r\ge0$ to report $r$. All other cases give silence.

* The initial clock starts with `DD`. Even with the cut, the first step of sweep one reads `D` and appends `zydzz`. A `d` persists through the intermediate steps and an early partner is available.
* The virtual word for sweep two starts with `zy` and ends in `b` from $T$. Both possible first letters produce a partner. The last old `b` persists until the sweep ends.
* The virtual third word has even length. With $k=0$ it needs no new partner. With $k=1$ the first cell produces a full core before the last old letter is read. In live commands a final `t` from $T$ hides the word until the end. In the erasing command the second output contains no `a`, and only `e` or the empty word is appended.

At a live boundary the cut removes at most one leading `D`. The clocks before $O$ and $Y$ close the first two counts. Each tile contains eight `a` letters, hence the decoder tests $E_M=4$ and $E_O=4r$. Prior to a successful final test the marker stays below four. During the successful final test the output is passive and its exponent is within three of its correct multiple of four. Any report therefore agrees with the true value. Both exponents are exact immediately before erasure, so at least one report occurs. The remaining `e` letters cannot report.

## 7. Source machines and optional shorter inputs

The [Tag13 reduction](../../papers/natural-halting/v1/Tag13.pdf) gives the finite gate list used here. For a reversible machine one flag is zero at the current state, the others are one. An enabled edge sets its latch to zero. The second stage executes the selected data and state changes. The inverse predicates restore all latches by backward determinism. Predicates are implemented by temporary changes to state flags followed by their reversal. Entry equal to halt uses an empty list.

For a standard deterministic machine the history transformation first records the edge index $i$ among $h$ edges by replacing history $H$ with $(h+1)H+h+1-i$ and returning the work register to zero. See Section 5 of the paper for termination of each transfer, reversibility, and preservation of the original computation. The code implements these two stages in `with_history` and `reversible`.

Each continuing period realizes one reversible transition, restores the clock invariant, and takes a finite positive number of tag steps. Induction on the simulated run now gives the claim, including silence throughout divergence. Applying the classical universality of counter machines to a fixed interpreter gives evaluation of partial computable functions under this output convention.

Two optional changes affect only the encoder.

1. Use the least $d$ with $\Delta^d m=0$ for each clock, retaining at least one pair in each of the first three clocks for the front and the two separators. Section 3 already allows this depth. The identity $\Delta^{2^j}=1+S^{2^j}$ permits a binary search over orders by cyclic shifts.
2. Replace each complete initial core, tile and optional `e` with its preimage letter `G`, `H`, `t` or `z`. Separate successive preimage letters by one `e`. The word of length $2n-1$ expands in $n$ steps to the required cut. Its first `G` produces an early partner and its final `t` prevents any report during unpacking.
