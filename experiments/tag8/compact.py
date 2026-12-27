"""Short, fixed Tag8 templates for the seven gate-level examples."""
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path

from tag8 import C, W, decode, literal, sweep


@dataclass(frozen=True)
class Clock:
    cells: int
    row: int
    gaps: tuple[int, int, int, int]
    bases: tuple[int, int, int, int, int]

    def render(self, Q, H):
        """Insert all five blocks at fixed gaps, then drop the first letter."""
        assert Q >= 0 and H >= 0
        pads = self.row ^ (self.row >> 1)
        blocks = {gap: base + 8 * value
                  for gap, base, value in zip((0, *self.gaps), self.bases, (Q, H, H, Q, Q))}
        parts = []
        for i in range(self.cells):
            if i in blocks:
                parts.append(W * (1 << blocks[i]))
            parts.append(C + 'e' * ((pads >> i) & 1))
        return ''.join(parts)[1:]

    def test_row(self, pairs):
        """Rotate to the test, where the two H disturbances have cancelled."""
        row = self.row
        # On these power-of-two clocks L differences restore the original row.
        for _ in range(self.cells - 2 * pairs):
            row ^= row >> 1
        return row


# The row stores the lane at each gap, starting at bit zero.
READ = Clock(16, 0xb783, (3, 5, 7, 13), (3, 6, 6, 2, 2))
INC = Clock(32, 0x93a2e681, (11, 13, 17, 27), READ.bases)
DEC = Clock(128, 0xd26a99985f9c636cdf4fbcf32a094496, (64, 96, 102, 114), (5, 2, 4, 4, 6))
SKIP = Clock(128, 0x8ebc48e42a6660221ed07b3c9e4d4734, (64, 96, 108, 116), (9, 2, 4, 6, 4))
# The same decrement clock, starting at its test with Q still positive.
LATE = Clock(DEC.cells, DEC.test_row(55), DEC.gaps, (2, 7, 7, 1, 1))

CASES = {
    'one': (READ, 0, 0), 'zero': (READ, 0, 1), 'inc': (INC, 0, 0),
    'dec': (DEC, 1, 0), 'skip': (SKIP, 0, 1), 'loop': (READ, 1, 0),
    'late': (LATE, 1, 0),
}


def check(name, directory=None):
    clock, q, h = CASES[name]
    w = start = clock.render(q, h)
    if directory:
        (directory / (name + '.txt')).write_text(w + '\n', encoding='ascii')
    elapsed = 0
    reports = []
    # A command pair has six sweeps. Allow the erasure and halving tail too.
    for _ in range(6 * clock.cells + 64):
        value = decode(w)
        if value is not None:
            reports.append((elapsed, value))
        w, steps = sweep(w)
        elapsed += steps
        if len(w) < 2 or w == start:
            break
    if name == 'loop':
        assert w == start and not reports
        time, value, final = '-', '-', 'cycle'
    else:
        assert w == 'b' and len(reports) == 1
        (time, value), = reports
        final = w
    if name == 'one':
        assert literal(start, elapsed) == (w, elapsed, reports)
    print(name, len(start), clock.cells, time, value, elapsed, final)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, help='also write initial words to this directory')
    args = parser.parse_args()
    if args.write:
        args.write.mkdir(exist_ok=True)
    for case in CASES:
        check(case, args.write)
