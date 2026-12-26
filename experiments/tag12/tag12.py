"""Tag12. Python 3.10+. No third-party packages.

The input compiler starts with a periodic program of zero-tested gates, or
with a reversible counter machine. The tag step has no access to this data.
This variant uses a zero register bias, six-row guards and paired clocks.
See README.md for the invariant, the decoder and the source-machine assumptions.
"""
from collections import deque
from dataclasses import dataclass


D0 = "DDDzDDyDezey"
I0 = "yzyyyIIIIzII"
W = "aayzaaaeaeyeaeae"
P = dict(e="", z="e", y="z",
         D="zydzz", d="G", G=D0,
         I="yiz", i="H", H=I0,
         a="b", b="t", t=W)
HIDDEN = frozenset("idHGbt")
TRANS = str.maketrans(P)


def step(word):
    return word[2:] + P[word[0]] if len(word) >= 2 else None


def read_groups(word):
    groups, n = [], 0
    for c in word:
        if c == "a":
            n += 1
        elif c in "DI" and n:
            groups.append(n)
            n = 0
            if len(groups) == 2:
                marker, size = groups
                y = (size.bit_length() - 4) // 4
                if marker == 128 and y >= 0 and size == 2**(4*y+3):
                    return y
                return None
    return None


def decode(word):
    return None if any(c in word for c in HIDDEN) else read_groups(word)


def F(word, u):
    """Virtual projection. This function does not implement a literal tag step."""
    return word[u::2].translate(TRANS)


def cell(kind, x):
    return D0 + "e"*x if kind == "D" else "e"*x + I0


def depth(bits):
    """Smallest d>=0 for which d cyclic backward differences vanish."""
    n = len(bits)
    assert n >= 2 and n & (n-1) == 0
    x = int(bits,2)
    if x==0:
        return 0
    order = 0
    # Over GF(2), Delta^(2^j) is XOR with a cyclic shift by 2^j.
    for j in range(n.bit_length()-2,-1,-1):
        b=1<<j
        rotated=(x>>b) | ((x&((1<<b)-1))<<(n-b))
        v=x^rotated
        if v:
            x=v
            order += b
    assert x == (1<<n)-1
    return order+1



def clock(bits, *, packed=False, shorten=False, front=False):
    """Generate either the clock word or the symbols that produce it."""
    n = len(bits)
    assert n >= 2 and n & (n-1) == 0
    d = max(int(front), depth(bits)) if shorten else n
    stream = int(bits, 2)
    right = []
    for _ in range(d):
        bit = stream & 1
        right.append(("z"*bit + "H") if packed else cell("I", bit))
        stream ^= stream >> 1
    left = "G" if packed else D0
    return left*d + "".join(reversed(right))


@dataclass
class Program:
    """One gate list per period. Each gate tests a register for zero.

    A firing gate updates other registers simultaneously. The caller must
    guarantee that a firing decrement always has a positive argument.
    """
    values: dict
    output: str
    halt_flag: str
    gates: list

    def columns(self):
        """Yield (initial exponent, program bits) for each register in order."""
        vals, o, q = self.values, self.output, self.halt_flag
        assert o in vals and q in vals and o != q
        assert all(type(n) is int and n >= 0 for n in vals.values())
        M, Y, T = "#mark", "#spare", "#last"
        assert not {M, Y, T} & vals.keys()
        order = [M, o, Y] + [r for r in vals if r != o] + [T]
        for j, ch in self.gates:
            assert j in vals and j not in ch and ch.keys() <= vals.keys()
            assert all(d in (-1, 0, 1) for d in ch.values())

        def column(r):
            def guard(test, delta):
                if r == test:
                    return "000011"
                if r == T:
                    return "111111"
                return {-1: "100001", 0: "111001", 1: "111111"}[delta.get(r, 0)]

            def group(test, delta, final=False):
                balance = "0000" if r == T else "1010"
                return (guard(test, {**delta, Y: 1}) + guard(Y, {}) + balance
                        + guard(Y, {})*(2 if final else 1) + guard(test, {Y: -1})
                        + balance)

            row = "".join(group(j, ch) for j, ch in self.gates)
            row += group(q, {M: 1}, final=True)
            row += "011000" if r == T else "100010"
            assert len(row) == 32*len(self.gates) + 44
            return row.ljust(1 << len(row).bit_length(), "1")

        for r in order:
            yield (0 if r == T else 4*vals.get(r, 0)), column(r)

    def encode(self, *, packed=False, shorten=False):
        """Return (physical word, period in commands).

        packed=True adds one initial unpacking sweep. shorten=True chooses
        clock depths independently. Both options preserve the tag table.
        """
        pieces = []
        prev = 0
        for j, (exponent, bits) in enumerate(self.columns()):
            length = len(bits)
            f = int(bits, 2)
            mask = format(prev ^ f, f"0{length}b")
            pieces.append(clock(mask, packed=packed, shorten=shorten, front=j<3))
            prev = f
            pieces.append(("t" if packed else W)*(1 << exponent))
        word = "".join(pieces)
        return ("e".join(word) if packed else word[1:]), length


def reversible(states, registers, edges, output):
    """Compile a reversible machine. First state is entry, last is halt.

    Each edge is (source, operation, register or None, destination).
    Reversibility, fresh entry, terminal halt and progress on the run are
    caller hypotheses, not checked here. Use the history transform for a
    non-reversible machine, as in Tag13. Registers have string names.
    """
    assert states and len(set(states)) == len(states) and output in registers
    flags = {s:f"#q{j}" for j,s in enumerate(states)}
    latch = [f"#l{j}" for j in range(len(edges))]
    const = "#zero"
    assert all(not r.startswith("#") for r in registers)
    vals = {**registers, **{flags[s]:int(s != states[0]) for s in states},
            **dict.fromkeys(latch,1), const:0}
    before, middle, after = [], [], []
    for i,(src,op,r,dst) in enumerate(edges):
        assert op in {"inc","dec","nop","zero","pos"}
        assert op == "nop" or r in registers
        s, t, l = flags[src], flags[dst], latch[i]

        def select(flag, operation, d):
            adjust = []
            if operation in ("pos","dec"):
                adjust = [(r,1)]
            if operation == "zero":
                adjust = [(const,1),(r,-1)]
            return ([(a,{flag:b}) for a,b in adjust] + [(flag,{l:d})]
                    + [(a,{flag:-b}) for a,b in reversed(adjust)])

        before += select(s,op,-1)
        ch = {} if src == dst else {s:1,t:-1}
        if op in ("inc","dec"):
            ch[r] = 1 if op == "inc" else -1
        middle.append((l,ch))
        after += select(t,{"inc":"dec","dec":"inc"}.get(op,op),1)
    return Program(vals,output,flags[states[-1]],before+middle+after)


def with_history(states, regs, edges, output):
    """Return arguments to tag12.reversible. First state is entry, last is halt."""
    assert states and len(states) == len(set(states)) and output in regs
    assert all(isinstance(r, str) and not r.startswith("#") for r in regs)
    H, R = "history", "scratch"
    while H in regs:
        H += "_"
    while R in regs:
        R += "_"
    values = {**regs, H:0, R:0}
    entry, end = states[0], states[-1]
    if entry == end:
        assert not edges
        return [entry], values, [], output
    def base(q):
        return ("base", q)

    def pos(q, j):
        return ("pos", q, j)
    new = []

    def add(src, op, r, dst):
        new.append((src, op, r, dst))

    for i, (s, op, r, q) in enumerate(edges):
        assert s in states and q in states and s != end and q != entry
        assert op == "nop" or r in regs
        start, loop, dec, inc = [(u,i) for u in ("start","loop","dec","inc")]
        add(base(s), op, r, start)
        add(start, "zero", R, loop)
        add(loop, "dec", H, dec)
        add(dec, "inc", R, inc)
        add(inc, "pos", R, loop)
        add(loop, "zero", H, pos(q,i))

    h = len(edges)
    for q in dict.fromkeys(edge[3] for edge in edges):
        for j in range(h+1):
            mid = ("mid", q, j)
            add(pos(q,j), "inc", H, mid)
            add(mid, "pos", H, pos(q,j+1))
        extra = ("next",q)
        add(pos(q,h+1), "dec", R, extra)
        add(extra, "pos", H, pos(q,0))
        add(pos(q,h+1), "zero", R, base(q))
    st = dict.fromkeys(q for e in new for q in (e[0],e[3]))
    return ([base(entry)] + [q for q in st if q not in [base(entry),base(end)]]
            + [base(end)], values, new, output)


def standard(states, regs, edges, output):
    return reversible(*with_history(states, regs, edges, output))


def literal(word, limit):
    """Check the decoder at each literal step. O(1) update for hidden letters."""
    q = deque(word)
    bad = sum(c in HIDDEN for c in q)
    delta = {c:sum(d in HIDDEN for d in s)-(c in HIDDEN) for c,s in P.items()}
    i, peak, hits = 0, len(q), []
    while len(q) >= 2 and i < limit:
        if bad == 0:
            v = read_groups(q)
            if v is not None:
                hits.append((i,v))
        a, b = q.popleft(), q.popleft()
        q.extend(P[a])
        bad += delta[a] - (b in HIDDEN)
        i += 1
        if len(q) > peak:
            peak = len(q)
    return i, hits, peak, "".join(q)


def by_sweeps(word, limit):
    """Independent bulk run of literal sweeps, including odd-cut consumption.
    Checks reports at command boundaries only. Compare against literal().
    """
    steps, hits = 0, []
    for j in range(3*limit):
        if j % 3 == 0:
            val = decode(word)
            if val is not None:
                hits.append((steps,val))
        n = len(word)
        assert n >= 2
        if n % 2:
            assert word[:-1:2].strip("e"), "Missing early partner"
        word = F(word, 0)[n % 2:]
        steps += (n+1)//2
        if j % 3 == 2 and word.count("e") == len(word):
            assert len(word) % 2
            return steps+len(word)//2, hits, "e", (j+1)//3
    return steps, hits, word, limit
