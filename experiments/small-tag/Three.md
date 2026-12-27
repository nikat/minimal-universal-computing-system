# Three letters found by looking at runs

Research note • 27 December 2026 • Mathematical arguments for restricted families

## From a four-letter hit to a three-letter table

The leading four-letter example in [the scan](scan4.txt) was

    a → ε     b → b     c → cd     d → cbdb

No production contains a. Thus the restriction to words over b,c,d is closed. In particular, replacing the skipped a's of the witness daba by b gives dbbb, with the same word after two literal steps. This subsystem is the subject of the first two propositions.

Put $C=cd$, $D=cbdb$, $U_m=C^mD$. Let $F_i$ concatenate productions of letters at positions congruent to $i$ modulo two, counting from zero. A sweep through a word of even length appends its $F_0$ image. When the length is odd, the unpaired last letter consumes the first appended letter, so the image loses its first letter. This requires an appended partner. The three rules are nonempty, and every odd full sweep used below starts with at least three letters.

The following identities are exact.

| Block | First lane $F_0$ | Second lane $F_1$ |
|---|---|---|
| $C$ | $C$ | $D$ |
| $D$ | $CD$ | $bb$ |
| $U_m$ | $U_{m+1}$ | $D^m bb$ |

They follow by alternating selection, since $C,D$ have even length. In particular $D$ grows without bound. Each sweep adds two letters and takes $m+2$ literal steps on $U_m$. These sweeps neither read a b nor shorten the word at intervening steps.

## Proposition 1. Multiplication with one observation and a fixed terminal symbol

For positive integers $k,n$ use the separated encoding

$$
E(k,n)=b^{3\cdot 2^k}D^n.
$$

Recognise the regular language $b(D^+bb)^+$ and return the number of lowercase d letters there. Return no answer elsewhere. Then the answer appears exactly once, equals $kn$, and the queue later halts at b.

**Proof.** For the first $k$ sweeps the b prefix is even. It halves and every $U_m$ grows to $U_{m+1}$. The word becomes $b^3 U_k^n$. Its next sweep emits two b's followed by $(D^k bb)^n$ and the odd cut consumes the first b. This leaves

$$
b(D^k bb)^n.
$$

There are $kn$ copies of d. In the next sweep the leading b selects lane one throughout the even suffix. Each $D$ contributes two b's, each pair $bb$ one b. The cut eats the leading output b. The remaining $b^{(2k+1)n}$ shrinks by one letter per step to b.

For uniqueness, during growth the unconsumed b prefix always has even length, and subsequent old block heads lie on c or d. During the sweep starting with three b's the initial prefix fails. After the first step the prefix is bcd since $k>0$. Later old heads are d inside $C$, or b inside $D$. The first b in $D$ is followed by d, and the last b is followed by cd or by the two newly appended b's. None begins bcb. In the destructive sweep after its first step only b's are appended. As long as any d remains, the original three trailing b's are followed by at least one more b. Every recognised word has exactly three trailing b's. Once no d remains, recognition is impossible. This covers every literal configuration.

The reporting time, measured before the next step, is

$$
3(2^k-1)+n[k(k-1)/2+2k]+2+n(k+2).
$$

Halting takes another $2(2k+1)n$ steps. The input length is exponential in $k$. The decoder counts letters and the initial blocks depend separately on the two factors. The construction therefore exhibits multiplication inside the queue even under this simple encoding.

## Proposition 2. Arbitrary finite sequences of sweep lanes

Attach a prefix $b^N$ to the fixed suffix $D$. For any binary word of length $t$ there is a computable $N$ such that the chosen lanes entering the evolving suffix over the next $t$ sweeps spell that word.

**Proof.** Track the suffix conceptually, even if it also begins with b's. With current prefix length $N_i$ and suffix $V_i$ the incoming bit is $p_i=N_i \bmod 2$. The suffix becomes $F_{p_i}(V_i)$. Write $c_i=(N_i+|V_i|) \bmod 2$. The next prefix length is

$$
N_{i+1}=(N_i+p_i)/2-c_i.
$$

The cut removes a letter from the prefix output if needed. With preceding bits fixed, $N_i=(N+A_i)/2^i$ with known $A_i$. Changing $N$ by $2^i$ changes $N_i$ by one without changing any earlier lane. Thus exactly one of two lifts modulo $2^{i+1}$ gives the requested bit. After all lifts add $3\cdot 2^t$ to the least residue. Since $N_{i+1}\ge N_i/2-1$, the prefix is long enough on every required sweep.

This is a finite preprogrammed itinerary. Its length is chosen before execution. There is no proof here of a self-sustaining universal processor.

## Proposition 3. Iterating any fixed nonerasing binary morphism

A related construction works for any fixed substitution $s$ on c,d sending each letter to a nonempty binary word. Insert b after each letter via $J(c)=cb,J(d)=db$ and extend $J$ by concatenation. Use three productions

$$
P(b)=b,\qquad P(c)=J(s(c)),\qquad P(d)=J(s(d)).
$$

On $b^{2^k}J(v)$ with nonempty $v$ and $k\ge0$, the system reaches $bJ(s^k(v))$ after $k$ sweeps. This follows by the even-prefix argument. A decoder recognises exactly $b(cb\mid db)^+$, reading its payload at the odd positions. It can output the length, or an injective natural code for the payload. The next sweep has odd length, selects only b's and leaves $b^{|s^k(v)|}$. The word halts at b after exactly $2|s^k(v)|$ steps from observation.

During growth, a remaining prefix is even and each subsequently selected old letter belongs to c,d. During destruction the first step already gives two trailing b's and subsequent selections append only b's. Hence no extra report occurs. This also covers $k=0$.

The table depends on the substitution. For Fibonacci substitution $s(c)=cd,s(d)=c$ the productions are $b,cbdb,cb$. None of these propositions establishes universality.

[Multiplier code](three.py) · [Literal log](three.txt) · [Morphism code](morphism.py) · [Checks](morphism.txt)
