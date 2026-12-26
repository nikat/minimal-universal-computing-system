"""Reproduce the Tag12 examples with Python 3.10 or newer."""
import argparse
from itertools import product
from pathlib import Path
import random

from tag12 import (
    P, W, F, Program, cell, clock, depth, step, decode, literal, by_sweeps,
    standard, reversible, with_history,
)


def local_checks():
    assert len(P) == 12 and not set("".join(P.values())) - P.keys()
    for kind, x, u, p, k in product("DI", *([range(2)]*4)):
        s = u if kind == "D" else u ^ x
        w = cell(kind, x)
        first = F(w, u)
        second = F(first, p)
        out = F(second, k)
        assert len(w) % 2 == x and len(first) % 2 == len(second) % 2 == 0
        assert out == ("e"*(1+s) if (p, k) == (1, 0) else cell(kind, s ^ k))
    for p, k in product(range(2), repeat=2):
        for w, u, target in ((W, 0, "" if (p,k) == (1,0) else W*2),
                             (W*2, 1, W), (W, 1, "" if p else W)):
            first = F(w, u)
            second = F(first, p)
            assert len(first) % 2 == int(u == 1 and w == W)
            assert len(second) % 2 == 0 and F(second, k) == target
    assert step("") is None and step("e") is None
    assert step(step("aaz")) == "e"
    print("OK: 32 cell and 12 tile cases")


def clock_checks():
    rng = random.Random(17)
    checks = 0
    for n in (2, 4, 8, 16, 32):
        masks = range(1 << n) if n <= 8 else [rng.getrandbits(n) for _ in range(12)]
        for mask in masks:
            bits = format(mask, f"0{n}b")
            w = clock(bits)
            for t in range(3*n):
                assert len(w) % 2 == int(bits[t % n])
                u = rng.randrange(2)
                f = F(w, u)
                assert not len(f) % 2
                options = []
                for p, k in product(range(2), repeat=2):
                    g = F(f, p)
                    assert not len(g) % 2
                    out = F(g, k)
                    assert len(out) % 2 == int(bits[(t+1) % n])
                    if (p,k) == (1,0):
                        assert set(out) == {"e"}
                    else:
                        assert out.count("D") == out.count("I") == 6*n
                        options.append(out)
                    checks += 1
                w = rng.choice(options)
    print(f"OK: {checks} clock transitions, including erasure")


def one_period(program, values):
    data = values.copy()
    for x, changes in program.gates:
        if data[x] == 0:
            for r, d in changes.items():
                data[r] += d
                assert data[r] >= 0
    return data


def check_history():
    # Merge two incoming edges at halt. The original machine loses information.
    # Test the gate program against exact expected history and output.
    for n in range(5):
        for direct in [False,True]:
            edges = [(0, "zero", "x", 2), (0, "dec", "x", 1), (1, "inc", "o", 2)]
            if direct:
                edges[2] = (1, "nop", None, 2)
            st, init, tr, o = with_history([0,1,2], {"x":n,"o":0}, edges, "o")
            prog = reversible(st, init, tr, o)
            y = prog.values.copy()
            for step in range(100):
                if y[prog.halt_flag] == 0:
                    break
                y = one_period(prog, y)
                assert sum(y[f"#q{j}"]==0 for j in range(len(st)))==1
                assert all(y[f"#l{j}"]==1 for j in range(len(tr)))
            assert y[prog.halt_flag]==0 and y["history"]==(4 if n==0 else 14)
            assert y["scratch"] == 0 and y["x"] == max(n-1,0)
            assert y[o] == int(n>0 and not direct)
    print("OK: 10 history-transform tests at gate level")

    assert standard([0], {"o": 1}, [], "o").encode() == example("id1").encode()


def check_row(x, a, b, q, da, db):
    if not x and (a+da < 0 or b+db < 0):
        return 0
    program = Program(dict(out=a, x=x, b=b, q=q), 'out', 'q', [('x', {'out':da, 'b':db})])
    columns = [c for _, c in program.columns()]
    L = len(columns[0])
    assert len(columns) == 7 and all(len(c) == L for c in columns)
    # Order M O Y X B Q T.
    exp = [4*v for v in (0,a,0,x,b,q)] + [0]
    lane = 1
    reports = 0
    out = a + (not x)*da
    end = [4*v for v in (0,out,0,x,b+(not x)*db,q)] + [0]
    for n, bits in enumerate(zip(*columns)):
        if exp[0] == 4 and (exp[1])%4 == 0:
            assert not q and exp[1] == 4*out
            reports += 1
        signs = [lane ^ int(c) for c in bits]
        failures = [j for j, (s, e) in enumerate(zip(signs, exp)) if s and not e]
        assert len(failures) <= 1
        p = signs[-1]
        k = p ^ bool(failures)
        if p and not k:
            assert failures == [6] and not any(signs[:-1])
            assert n == 70 and columns[-1][n+1] == '1'
            assert not q and reports and exp == [4]+end[1:]
            return 1
        assert not failures or (not p and k)
        exp = [max(0, e+1-2*s) for e,s in zip(exp,signs)]
        lane = k
        if n == 31:
            assert exp == end and lane == 1
    assert q and not reports and exp == end and lane == 1
    return 1


def example(name):
    if name in ("id0", "id1", "id2"):
        # The identity with the otherwise unused history and work slots.
        return reversible(["halt"], {"out":int(name[2:]),"hist":0,"work":0}, [], "out")
    if name == "inc":
        return reversible(["start","halt"], {"out":0},
                          [("start","inc","out","halt")], "out")
    if name == "chain":
        return reversible(["start","middle","halt"], {"out":0},
                          [("start","nop",None,"middle"),
                           ("middle","inc","out","halt")], "out")
    if name == "loop":
        # A stationary gate program. The halt flag stays positive.
        return Program({"out":0,"q":1}, "out", "q", [])
    if name == "twice":
        return Program({"out":0,"q":2,"zero":0}, "out", "q",
                       [("zero", {"q":-1,"out":1})])
    if name in ("zero","positive"):
        return Program({"out":0,"q":0,"x":int(name == "positive")}, "out", "q",
                       [("x",{"out":1})])
    raise ValueError(name)


EXPECTED = {"id0":0, "id1":1, "id2":2, "inc":1, "chain":1, "loop":None,
            "twice":2, "zero":1, "positive":0}


def check_depth():
    count = 0
    for n in (2, 4, 8, 16):
        for mask in range(1 << n):
            x = mask
            d = 0
            while x:
                x ^= (x >> 1) | ((x & 1) << (n-1))
                d += 1
            assert d == depth(format(mask, f"0{n}b"))
            count += 1
    print(f"OK: {count} minimal clock depths")


def check_decoder():
    first = "a"*128 + "D"
    assert decode(first + "a"*8 + "I") == 0
    assert decode(first + "a"*128 + "I") == 1
    assert decode(first + "a"*9 + "I") is None
    assert decode(first + "a"*8) is None
    assert decode(first + "a"*8 + "Ib") is None
    assert decode("a"*127 + "D" + "a"*8 + "I") is None


def check(name, slow, short, lean_word=None):
    program = example(name)
    word, period = program.encode(shorten=short)
    packed, same = program.encode(shorten=short, packed=True)
    boot = (len(packed)+1)//2
    assert period == same and F(packed, 0)[1:] == word
    i, early, _, expanded = literal(packed, boot)
    assert (i, early, expanded) == (boot, [], word)
    if not short:
        boot = 0
    start = packed if short else word
    if lean_word is not None:
        assert lean_word == start, f"Lean and Python disagree on {name}, short={short}"
        start = lean_word
    limit = period*4
    steps, hits, last, rows = by_sweeps(word, limit)
    steps += boot
    hits = [(index+boot, value) for index, value in hits]
    if name == "loop":
        assert len(last) > 1 and not hits and rows == limit
    else:
        assert last == "e" and len(hits) == 12
        assert all(v == EXPECTED[name] for _, v in hits)
        assert 0 <= hits[0][0] < steps
        expected_rows = 32*len(program.gates) + 39
        if name in ("chain", "twice"):
            expected_rows += period
        assert rows == expected_rows
    if slow:
        i, reports, peak, final = literal(start, steps + int(name != "loop"))
        assert (i, reports, final) == (steps, hits, last)
    reference = {
        ("id1", False): (12794, 110204, 718778),
        ("inc", False): (50398, 11693004, 14039419),
        ("id1", True): (2027, 606416),
        ("inc", True): (9169, 13412579),
    }
    if (name, short) in reference:
        actual = (len(start), steps) if short else (len(start), hits[0][0], steps)
        assert actual == reference[name, short]
    print(name, len(start), period, rows, hits[0][0] if hits else "-", len(hits),
          hits[0][1] if hits else "-", steps, last if len(last) <= 1 else "prefix",
          peak if slow else "-", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", nargs="*", help=" ".join(EXPECTED))
    parser.add_argument("--literal", action="store_true", help="also simulate every tag step")
    parser.add_argument("--short", action="store_true", help="pack input and shorten clocks")
    parser.add_argument("--emit", type=Path, help="write a single example word and exit")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O so checks are active")
    if any(name not in EXPECTED for name in args.examples):
        parser.error("Choose examples from " + " ".join(EXPECTED))
    if args.emit:
        if len(args.examples) != 1:
            parser.error("--emit requires exactly one example")
        w, _ = example(args.examples[0]).encode(packed=args.short, shorten=args.short)
        args.emit.write_text(w + "\n", encoding="ascii")
        return
    local_checks()
    check_decoder()
    clock_checks()
    check_depth()
    check_history()
    cases = product(range(3), range(3), range(3), range(2), (-1, 0, 1), (-1, 0, 1))
    total = sum(check_row(*v) for v in cases)
    assert total == 452
    print(f"OK: {total} admissible schedules")
    print("case initial period rows first reports value steps final peak")
    for name in args.examples or EXPECTED:
        check(name, args.literal, args.short)


if __name__ == "__main__":
    main()
