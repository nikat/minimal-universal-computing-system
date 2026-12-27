"""The seven rules, current-word decoder and compact inputs for a 2-tag system."""

from collections import deque

PROD = {
    "D": "dzz", "d": "zG", "G": "zzDDDDzzDDDeDe",
    "a": "b", "b": "eaeaeaeaaz", "z": "e", "e": "",
}
PADS = (1, 1, 1, 0, 2, 0, 2, 0, 1, 1, 1, 0, 2, 1, 1, 0, 2, 1, 2, 1)


def word(n: int, h: int) -> str:
    """Tag7.Compact.word. The choice n fixes a template, h fills its input."""
    if n < 0 or h < 0:
        raise ValueError("The template and input indices must be nonnegative")
    row = PROD["b"] * 2**(2 + 4*n)
    gaps = {
        3: "bbbbe" * 2**(1 + 4*n),
        13: PROD["b"] * 2**(6 + 4*h),
        15: row,
        17: row,
    }
    return "".join(gaps.get(i, "") + PROD["G"] + "e"*p for i, p in enumerate(PADS))


def decode(queue: deque[str]) -> int | None:
    """Read the current word, including the initial or a terminal word."""
    if len(queue) < 2 or queue[0] != "z" or queue[1] != "D":
        return None
    counts = []
    count = 0
    for letter in queue:
        if letter in "dG":
            return None
        if letter == "a":
            count += 1
        elif letter == "D" and count:
            counts.append(count)
            count = 0
    # The scan discards a final group without a closing D.
    if len(counts) < 3 or any(c != 10 for c in counts[1:]):
        return None
    x = counts[0]
    j = (x // 5).bit_length() - 1
    if j < 5 or (j - 5) % 4 or x != 5 * 2**j:
        return None
    v = (j - 5) // 4 + 2
    return (v & -v).bit_length() - 1


def replay(start: str, limit: int) -> tuple[list[tuple[int, int]], str]:
    """Perform exactly limit pair deletions, checking all limit + 1 words."""
    queue = deque(start)
    hidden = sum(c in "dG" for c in queue)
    added = {c: sum(t in "dG" for t in w) for c, w in PROD.items()}
    reports = []
    for step in range(limit + 1):
        # A positive count rules out a report without scanning the queue.
        if not hidden:
            value = decode(queue)
            if value is not None:
                reports.append((step, value))
        if step == limit:
            break
        if len(queue) < 2:
            raise ValueError(f"Early halt at step {step}")
        first, second = queue.popleft(), queue.popleft()
        queue.extend(PROD[first])
        hidden += added[first] - (first in "dG") - (second in "dG")
    return reports, "".join(queue)
