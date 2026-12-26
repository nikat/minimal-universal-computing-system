"""Optional cross-check. Feed the Lean-generated queues to a direct Python simulator."""
from collections import deque
from subprocess import check_output
from pathlib import Path
from hashlib import sha256

P = dict(e="", z="e", y="z", v="yyyy", I="izii", D="dzdd",
         i="H", d="G", H="evII", G="DDev", a="b", b="t", t="aayzaaaeaeyeaeae")
BAD = set("idHGbt")

def observe(q):
    groups = []
    n = 0
    for c in q:
        if c == "a":
            n += 1
        elif c in "DI" and n:
            groups.append(n)
            n = 0
            if len(groups) == 2:
                break
    if len(groups) == 2 and groups[0] == 2048:
        k = groups[1].bit_length() - 1
        if k >= 7 and (k-7) % 4 == 0 and groups[1] == 1 << k:
            return (k-7) // 4
    return None

def check(w, label):
    if not w or set(w) - P.keys():
        raise ValueError("Invalid input from Lean")
    q = deque(w)
    bad = sum(c in BAD for c in w)
    delta = {c:sum(d in BAD for d in word) - (c in BAD) for c,word in P.items()}
    i = count = 0
    first = None
    while len(q) >= 2:
        if bad == 0:
            v = observe(q)
            if v is not None:
                if v != 1:
                    raise RuntimeError((i, "wrong report", v))
                count += 1
                if first is None:
                    first = i
        a, b = q.popleft(), q.popleft()
        q.extend(P[a])
        bad += delta[a] - (b in BAD)
        i += 1
        if i > 100_000_000:
            raise RuntimeError("Smoke-test step limit reached")
    if not count or list(q) != ["e"]:
        raise RuntimeError("Report or final word mismatch")
    print(f"{label}: {len(w)} symbols, first 1 at step {first}, {count} reports, {i} steps, final e")
    print("Input SHA-256", sha256(w.encode("ascii")).hexdigest())

if __name__ == "__main__":
    raw = check_output(["lake", "env", "lean", "--run", "Smoke.lean"],
                       cwd=Path(__file__).resolve().parent, text=True)
    identity, increment = raw.splitlines()
    check(identity, "identity(1)")
    check(increment, "increment(0)")
