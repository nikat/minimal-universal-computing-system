"""Recover the writer and the two numeric command preimages by finite search."""
from collections import deque
from functools import cache
from itertools import product

from register import BITS, L, R, ROWS, S, T, cascade, local, memory

forward = cache(cascade)


@cache
def backward(token, outgoing, trace):
    """At each stage only standalone a changes the lane."""
    incoming = []
    word = token
    for q, p in zip(outgoing, trace, strict=True):
        lane = q ^ (word.count('a') % 2)
        incoming.append(lane)
        word, end = local(word, lane, p)
        assert end == q
    return word, tuple(incoming)


@cache
def prefixes(trace, target):
    # The first a absorbs every leading cut throughout the cascade.
    w = 'a'
    state = []
    for p in trace:
        w, q = local(w, 0, p)
        w = w[p:]
        state.append(q)
    if not target.startswith(w):
        return {}
    seen = {(tuple(state), w): 'a'}
    queue = deque(seen)
    while queue:
        key = queue.popleft()
        lanes, word = key
        for token in 'aCD':
            out, end = forward(token, lanes, trace)
            nxt = end, word + out
            if target.startswith(word + out) and nxt not in seen:
                seen[nxt] = seen[key] + token
                queue.append(nxt)
    return seen


def match(h, p):
    yes, no = memory([1]), memory([0])
    left0, left1 = prefixes(h, yes), prefixes(p, yes)
    if not left0 or not left1:
        return
    hits = {}
    for target in (yes, no):
        # A right input is shared between rows. Read it from right to left.
        root = h, p, yes, target
        seen = {root: ''}
        queue = deque(seen)
        while queue:
            key = queue.popleft()
            x, y, a, b = key
            if (x, a) in left0 and (y, b) in left1:
                if target == yes:
                    hits[key] = seen[key]
                elif key in hits:
                    return (left0[x, a], left1[y, b]), (hits[key], seen[key]), (h, p)
            for token in 'aCD':
                v, i = backward(token, x, h)
                w, j = backward(token, y, p)
                if a.endswith(v) and b.endswith(w):
                    nxt = i, j, a.removesuffix(v), b.removesuffix(w)
                    if nxt not in seen:
                        seen[nxt] = token + seen[key]
                        queue.append(nxt)
        if not hits:
            return


def writer():
    for depth in range(1, 6):
        traces = list(product(BITS, repeat=depth))
        for h, p in product(traces, repeat=2):
            if h != p and sum(h) == sum(p):
                found = match(h, p)
                if found:
                    return found


def command(target, cap=3):
    # Both row traces must produce the same prescribed suffix.
    h, p = ROWS
    root = h, p, 0, 0
    seen = {root: ''}
    queue = deque(seen)
    while queue:
        key = queue.popleft()
        x, y, a, b = key
        if (x, y) == ROWS and a == b == len(target):
            return seen[key]
        for token in 'aCD':
            v, i = forward(token, x, h)
            w, j = forward(token, y, p)
            if target.startswith(v, a) and target.startswith(w, b):
                u, z = a + len(v), b + len(w)
                nxt = i, j, u, z
                if abs(u-z) <= cap and nxt not in seen:
                    seen[nxt] = seen[key] + token
                    queue.append(nxt)


if __name__ == '__main__':
    result = writer()
    print('Left, right and row traces:', result)
    assert result == (L, R, ROWS)
    for k in BITS:
        suffix = command(T[k])
        print('Preimage', k, suffix)
        assert suffix == S[k]
