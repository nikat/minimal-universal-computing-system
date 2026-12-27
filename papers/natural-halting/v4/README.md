# Seven symbols suffice for universal 2-tag evaluation with natural halting

**Nikita Miropolskiy** · Version 4 · 27 December 2026 · [Version history](../README.md)

[Paper (25 pages)](Tag7.pdf) · [LaTeX](main.tex) · [One-page supplement](Checkpoints.pdf) · [Proof guide](../../../lean/Tag7/README.md) · [Run the examples](../../../experiments/tag7/README.md) · [По-русски](../../../experiments/tag7/README.ru.md)

| Archive | Revision of this work | Files |
| --- | --- | --- |
| [aiXiv](https://aixiv.online/abs/2612.11085) | 2612.11085v2 | [PDF](https://aixiv.online/pdf/2612.11085v2) · [Source](https://aixiv.online/src/2612.11085v2) |
| [Hexagon](https://hexagonmath.org/abs/2612.08563v4) | 2612.08563v4 | [PDF](https://hexagonmath.org/pdf/2612.08563v4) · [Source archive](https://hexagonmath.org/src/2612.08563v4) |

The numbering differs because [project version 3](../v3/README.md) was the first aiXiv deposit. Both published versions use the same LaTeX source and the same [proof revision](https://github.com/nikat/minimal-universal-computing-system/tree/1eb0ce66c696d3f5f51b13a72a957394ff1ceb58). The [aiXiv record](aixiv.json) points to the [research summary](research-summary.md).

## What changed

A single seven-letter table evaluates every partial recursive function of finite arity. The program fixes a finite input template. A defined input produces one report strictly before the word shrinks to `b`. An undefined input runs forever in silence. The decoder sees only the current word. Two tests of **one copy** of a register and a shared helper replace the two copies in version 3.

[Section 2](https://aixiv.online/pdf/2612.11085v2#page=2) distinguishes a unique value from a unique reporting time. On a fixed run with a fixed decoder, the latter is strictly stronger. In the [13-letter example](../v1/Tag13.pdf), 30 different steps report 1, beginning at 169,942 and 224,727. This satisfies agreement. [Cappallo's Theorem 1](https://hexagonmath.org/pdf/2612.00127v2#page=1) also permits repeated reports of the same value. The comparison makes no claim about how often his machine actually reports or about relative computational power. Versions 2 and 3 already required exactly one report.

[Section 5](https://aixiv.online/pdf/2612.11085v2#page=5) gives one proof for the open interval inside **every** three-sweep command, including erasure. It covers both intermediate sweep boundaries and the junction of old and newly appended letters. A command can report only at an endpoint. The proof places no condition on the survival of a clock cell at the end.

## An example with 20 clock cells

[Section 3](https://aixiv.online/pdf/2612.11085v2#page=3) constructs the word explicitly. For template `n = 0`, put `s = 16^h`. [Proposition 3](https://aixiv.online/pdf/2612.11085v2#page=6) gives the exact times in pair deletions for every natural input `h`.

| Quantity | General formula | `h = 0` | `h = 126` |
| --- | --- | ---: | --- |
| Starting length | `390 + 640s` | 1,030 | `390 + 640·2^504` |
| Unique report | `962 + 944s` | 1,906 | `962 + 944·2^504` |
| Value | Exponent of 2 in `h + 2` | 1 | 7 |
| Halt at `b` | `3056 + 3442s` | 6,498 | `3056 + 3442·2^504` |

The last column follows from the symbolic proof. The starting word would have over $10^{154}$ letters. For `n > 0` the word returns to its initial state in silence after 32 commands. The same rules and decoder apply to both families. These short templates are separate from the general compiler.

The [supplement](Checkpoints.pdf) ([LaTeX](checkpoints.tex)) spells out the pre-halt condition in the comparison table and lists all twelve command starts. Only two start with `zD`. After six sweeps the counts are `[160s, 10, 10]`. After nine they are `[5]`, too few for another report. The minimum middle exponent through sweep 36 is `2 + 4h`, attained after sweeps 12 and 13. The supplement is a separate file and leaves the published article unchanged.

## From the paper to Lean

| Location | Formal result |
| --- | --- |
| Theorem 1, §§1 and 16 | [`Tag7.seven_symbols`](../../../lean/Tag7.lean#L27) covers every finite arity |
| §2 | [`FirstReport`](../../../lean/Tag7/Statement.lean#L105) and [`FirstReport.at_time`](../../../lean/Examples/SevenTimes.lean#L21) specify a unique step |
| §3 | [`Compact.one`](../../../lean/Tag7/Compact.lean#L25) checks the literal run to step 6,498 |
| Lemma 2, §5 | [`Tag7.command`](../../../lean/Tag7/Safety.lean#L97) proves silence between command endpoints |
| Proposition 3, §6 | [Length and times](../../../lean/Examples/SevenTimes.lean#L186), [answer 7](../../../lean/Examples/SevenTimes.lean#L223) and [silent return](../../../lean/Examples/SevenFrames.lean#L191) |
| Lemma 7, §14 | [`Tag7.universal`](../../../lean/Tag7/Universal.lean#L27) simulates standard counter machines |
| Corollary 10, §16 | [Reduction to halting](../../../lean/Tag7/Consequences.lean#L79) without the decoder |
| §17 | [`Tag7.different_clock`](../../../lean/Examples/Tag7.lean#L12) exhibits a failed hypothesis of the earlier local lower bound |
| Supplement | [Table](../../../lean/Examples/SevenChecks.lean#L97), [each row on the actual word](../../../lean/Examples/SevenChecks.lean#L125), [minimum exponent](../../../lean/Examples/SevenChecks.lean#L165) and [remaining data](../../../lean/Examples/SevenChecks.lean#L171) |

The unrestricted minimum under natural halting remains open. The interval from 3 to 7 uses [De Mol's binary decidability result](https://doi.org/10.3233/FI-2010-257) externally. The bound of eight in [version 3](../v3/README.md) assumes specific local identities.

## Reproduce

The article pins [`1eb0ce66c696d3f5f51b13a72a957394ff1ceb58`](https://github.com/nikat/minimal-universal-computing-system/tree/1eb0ce66c696d3f5f51b13a72a957394ff1ceb58). With Lean 4.37.1 and Python 3.10 or later, run these commands from the repository root.

```sh
lake build
lake env leanchecker --verbose --fresh Tag7
lake env leanchecker --verbose --fresh Examples.SevenTimes
python3 scripts/check_tag7.py --lean
python3 scripts/check_tag7.py --times 126
```

The [supplementary proof](https://github.com/nikat/minimal-universal-computing-system/blob/0d33f7d8b0a603f932b3a4ff88e70301bbe3ebf5/lean/Examples/SevenChecks.lean) was added at `0d33f7d8b0a603f932b3a4ff88e70301bbe3ebf5`. At that revision or in this archive, run

```sh
lake build Examples.SevenChecks
lake env leanchecker --verbose --fresh Examples.SevenChecks
```

Both PDFs are standalone pdfLaTeX builds. Run from the repository root.

```sh
cd papers/natural-halting/v4
mkdir -p build
for source in main checkpoints
do
  pdflatex -no-shell-escape -halt-on-error -output-directory=build "$source.tex"
  pdflatex -no-shell-escape -halt-on-error -output-directory=build "$source.tex"
done
cmp build/main.pdf Tag7.pdf
cmp build/checkpoints.pdf Checkpoints.pdf
```

The byte comparisons assume the same TeX distribution and fonts (pdfTeX 1.40.29, TeX Live 2026). Both sites distribute the same LaTeX file. The aiXiv PDF is the archived build. Hexagon compiles the source and adds a linked identifier in the first page margin. All 25 pages match at 144 dpi outside that mark. The 149 original links are preserved.

| File | SHA-256 |
| --- | --- |
| [main.tex](main.tex) on both sites | `6a2a224fcd7f66d100ce65e6ec88aabf86e09d1cf1b4554f75fab742454c1919` |
| [Tag7.pdf](Tag7.pdf) on aiXiv | `27e0b0b1a7e256a0ffed83a6180c21a69e2d66ac8977ff93ffa53dd725cf1006` |
| [Hexagon v4 PDF](https://hexagonmath.org/pdf/2612.08563v4) | `44c3a0b1911889f5bd21d2d26265544d6c00fd16f7171a9ae9933f9c61707510` |
