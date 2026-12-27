"""A NAND writer, exact storage, timed read and a halting second NAND.

Run with Python 3.10+ and assertions enabled. The table, decoder, token
dynamics and memory encodings are imported from the original experiment.
"""
from itertools import accumulate, product

from hybrid import decode, expand, macro, replay, step
from interaction import memory, X

BITS = (0, 1)
ROWS = ((0, 1, 0, 0, 0), (1, 0, 0, 0, 0))
L = ('aaaCDCDD', 'aDDDaD')
R = ('a'*9 + 'CaD' + 'a'*7 + 'CaaaaC' + 'a'*18, 'DDaaaDaaaaaCaCaa')

# Optional continuation for a numeric second NAND.
S = ('aaaaDDaDDaaCDaDCDaCaaaaaCaDDaDDaCCCCCaDaa',
     'aaaaaaaCDDDaDCaaCaDaDDaaaaaaCaCaaCaaCaaaaCDDDaaaaaaCaaDaaaCaCaaaaaaaaaaaCCaaDaCaaa')
T = ('a'*10 + 'C' + 'a'*14, 'aaaaaaaDaaaCaaaaaaaDCCaaaaDDaaa')

# Optional continuation for a tape of arbitrary length, with a final 1.
START = 'aaaaaaaC'
DATA = ('CCCDaDDaCCCCCaDaCDaCDCDaCaaaaaCaaDaaa', 'DDaaaaaCCaCaDaCaaaCaaaaDaDDDD')
END = 'DDaaaaaCCaCaDaCaaaCaaaaaaaaaDaaaaaaaCaa'
LOOP = ((1, 1, 0, 0, 1), (0, 1, 1, 1, 1))


def tape(bits):
    return START + ''.join(DATA[k] for k in bits) + END


def local(word, lane, p):
    """Image of a suffix, without the leading cut, and its outgoing lane."""
    chunk = 'aaa' if p else 'a'
    out = []
    for c in word:
        if c == 'a':
            if not lane:
                out.append(chunk)
            lane ^= 1
        elif c == 'C':
            out.append('D' if lane else 'C')
        else:
            assert c == 'D'
            out.append(chunk*2 if lane else 'DC')
    return ''.join(out), lane


def cascade(word, lanes, trace):
    result = []
    for lane, p in zip(lanes, trace, strict=True):
        word, q = local(word, lane, p)
        result.append(q)
    return word, tuple(result)


def silent_shape(word):
    """A sufficient rejection test insensitive to trailing standalone a's."""
    gaps = word.split('D')
    return ('C' in word or len(gaps) == 1
            or any(x % 2 == 0 for x in accumulate(map(len, gaps[:-1]))))


def literal(word):
    """Check EVERY physical state up to, but excluding, the next M boundary."""
    w = expand(word)
    for _ in range(2):
        for _ in range((len(w)+1)//2):
            assert decode(w) is None
            w = step(w)
            assert w is not None
    v = macro(word)
    assert w == expand(v)
    return v


def write_check():
    for i, j in product(BITS, repeat=2):
        w = L[i] + R[j]
        for p in ROWS[i]:
            assert w.count('a') % 2 == p and silent_shape(w)
            w = literal(w)
        b = 1-i*j
        assert w == memory([b])
        mid = literal(w)
        assert mid == memory([b], 1) and literal(mid) == w
        print(f'Write {i}{j} -> E0({b}) -> E1({b}) -> E0({b})')
    for trace, loop in zip(ROWS, LOOP):
        assert cascade(START, trace, trace) == ('aa', loop)
        for k in BITS:
            assert cascade(DATA[k], loop, trace) == (X[k][2:] + 'aa', loop)
        assert cascade(END, loop, trace) == (X[1][2:], trace)
    print('Both tape loops and both exits verified')
    for n in range(5):
        for inputs in product(BITS, repeat=n+2):
            i, j, *bits = inputs
            w = L[i] + R[j] + tape(bits)
            for _ in range(5):
                w = macro(w)
            assert w == memory([1-i*j, *bits, 1])
    print('Tape writes checked for 0..4 extra bits')


def numerical():
    for k in BITS:
        for trace in ROWS:
            assert cascade(S[k], trace, trace) == (T[k], trace)
        tails = [T[k]]
        for p in (0, 1, 0):
            assert tails[-1].count('a') % 2 == 0
            tails.append(local(tails[-1], p, p)[0])
        assert tails[-1].count('a') % 2 == 1
        print(f'Command {k} suffixes:', *tails)
        for i, j in product(BITS, repeat=2):
            b = 1-i*j
            initial = L[i] + R[j] + S[k]
            w = initial
            for _ in range(5):
                w = literal(w)
            for d, tail in enumerate(tails):
                assert w == memory([b], d % 2) + tail
                w = literal(w)
            # Check the exact report word and boundary as well as its value.
            when = ((16, 18), (12, 34))[k][b]
            for _ in range(9, when):
                w = literal(w)
            marker = ('aaaaaDa' if not k else 'aaaaaDaaaaaaa' if not b
                      else 'a'*11 + 'DDD' + ('aaaaaaDDD')*3 + 'aaa')
            assert w == marker and decode(expand(w)) == 1-b*k
            assert macro(w) == 'a'*(5 if not k else 40 if b else 8)
            # Independently replay from step zero through natural stopping.
            t, hits, last, peak = replay(expand(initial), 4000)
            assert last == 'a' and len(hits) == 1
            at, y = hits[0]
            assert at < t and y == 1-b*k
            print(f'{i}{j}{k} stored={b} answer={y} report={at} halt={t} '
                  f'final={last} peak={peak}')


def timed_length(cycles, depth, seed):
    """Return initial unary length and length at release. No simulation."""
    assert cycles >= 0 and depth >= 0 and 0 < seed < 2**(depth+1) and seed % 2
    stride = 2**(depth+1)
    divisor = 3**(cycles+1)
    m = -seed * pow(stride, -1, divisor) % divisor
    z = seed + stride*m
    return 32*4**cycles*(z//divisor), z


def timed(i, j, bits, cycles, depth, seed):
    n, _ = timed_length(cycles, depth, seed)
    return L[i] + R[j] + tape(bits) + 'a'*n


def parity_table():
    # The trailing 1 is supplied by END. Lexicographic order 00, 01, 10, 11.
    programs = {}
    for h in range(1, 256, 2):
        row = ''
        for b, k in product(BITS, repeat=2):
            w = memory([b, k, 0, 1, 0, 1]) + 'a'*h
            for _ in range(7):
                if not silent_shape(w) or len(w) < 2:
                    break
                w = macro(w)
            else:
                if silent_shape(w) and len(w) >= 2:
                    row += str(w.count('a') % 2)
        if len(row) == 4:
            programs.setdefault(row, h)
    assert len(programs) == 16 and programs['1110'] == 89
    print('Truth table, seed and counts after 7 pairs from release')
    for row, h in sorted(programs.items()):
        counts = []
        for b, k in product(BITS, repeat=2):
            w = memory([b, k, 0, 1, 0, 1]) + 'a'*h
            for _ in range(7):
                w = literal(w)
            counts.append(w.count('a'))
            if row == '1110':
                v = literal(w)
                tail = len(v)-len(v.rstrip('a'))
                assert tail == (186, 1392, 555, 35)[2*b+k]
                assert (tail % 3 == 0) == bool(1-b*k)
        print(row, h, *counts)
    # End-to-end tests use macro(), including all write and storage phases.
    for cycles, i, j, k in product(range(4), BITS, BITS, BITS):
        w = timed(i, j, [k, 0, 1, 0], cycles, 7, 89)
        _, z = timed_length(cycles, 7, 89)
        data = [1-i*j, k, 0, 1, 0, 1]
        for _ in range(5):
            assert silent_shape(w)
            w = macro(w)
        for d in range(2*cycles):
            assert w.startswith(memory(data, d % 2))
            assert w.count('a') % 2 == d % 2 and silent_shape(w)
            w = macro(w)
        assert w == memory(data) + 'a'*z
        for _ in range(7):
            assert silent_shape(w)
            w = macro(w)
        assert silent_shape(w) and w.count('a') % 2 == 1-data[0]*k
    print('Timed NAND checked end to end for all inputs and 0..3 cycles')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    write_check()
    numerical()
    parity_table()
