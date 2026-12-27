"""Replay the four short Tag7 examples, optionally also in Lean."""

import argparse
from collections import deque
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments" / "tag7"))
from tag7 import PROD, decode, replay, word


class Case(NamedTuple):
    n: int
    h: int
    length: int
    steps: int
    report: tuple[int, int] | None  # (step, value), or a silent cycle


CASES = {
    "one": Case(0, 0, 1030, 6498, (1906, 1)),
    "zero": Case(0, 1, 10630, 58128, (16066, 0)),
    "two": Case(0, 2, 164230, 884208, (242626, 2)),
    "loop": Case(1, 0, 2380, 168317, None),
}


def answer(h: int) -> int:
    """Exponent of two in h + 2."""
    return ((h + 2) & -(h + 2)).bit_length() - 1


def returning_case(h: int) -> Case:
    """Exact times proved in Examples.SevenTimes, without expanding the queue."""
    if h < 0:
        raise ValueError("The input h must be nonnegative")
    factor = 16**h
    return Case(0, h, 390 + 640*factor, 3056 + 3442*factor,
                (962 + 944*factor, answer(h)))


def show_times(h: int):
    print(f"Template 0, h = {h} (exact formulas, no replay)")
    # Keep very large results readable and avoid constructing an enormous power.
    if h > 256:
        print(f"Initial length  390 + 640 * 16^{h}")
        print(f"Only report     {answer(h)} at step 962 + 944 * 16^{h}")
        print(f"Halt on b       step 3056 + 3442 * 16^{h}")
        return
    case = returning_case(h)
    time, value = case.report
    print(f"Initial length  {case.length}")
    print(f"Only report     {value} at step {time}")
    print(f"Halt on b       step {case.steps}")


def check_decoder():
    """Include rejected words that need not occur in the four runs."""
    signal = "zD" + "a"*160 + "D" + ("a"*10 + "D")*2
    if decode(deque(signal + "aaaa")) != 1:
        raise SystemExit("Decoder failed to discard an unfinished group")
    for bad in [signal[1:], signal + "d", signal + "G", signal[:-1],
                signal + "aD", signal.replace("a"*160, "a"*161),
                signal.replace("a"*160, "a"*320)]:
        if decode(deque(bad)) is not None:
            raise SystemExit("Decoder accepted a malformed signal")


def check_lean(words):
    args = []
    for c in CASES.values():
        fields = (c.n, c.h, c.steps, *(c.report or ()))
        args.append(",".join(map(str, fields)))
    cmd = ["lake", "env", "lean", "-s", "65536", "--run", "lean/Examples/SevenSeeds.lean"]
    lines = subprocess.check_output([*cmd, *args], text=True, cwd=ROOT).splitlines()
    if lines[:7] != [f"{letter}={w}" for letter, w in PROD.items()]:
        raise SystemExit("The seven Lean and Python productions differ")
    if lines[7:] != words:
        raise SystemExit("The Lean and Python initial words differ")
    print("Lean matched the seven rules, all four starting words and their traces.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean", action="store_true", help="also run Lean after lake build")
    mode.add_argument("--word", choices=CASES, help="print just this initial word")
    mode.add_argument("--times", type=int, metavar="H",
                      help="compute the proved times for template 0 on input H")
    args = parser.parse_args()
    if args.times is not None:
        if args.times < 0:
            parser.error("H must be nonnegative")
        show_times(args.times)
        return
    if args.word:
        c = CASES[args.word]
        print(word(c.n, c.h))
        return

    check_decoder()
    words = []
    for name, c in CASES.items():
        if c.n == 0 and returning_case(c.h) != c:
            raise SystemExit(f"{name} disagrees with the exact formulas")
        start = word(c.n, c.h)
        if len(start) != c.length:
            raise SystemExit(f"{name} has the wrong length")
        words.append(start)
        reports, end = replay(start, c.steps)
        if c.report is None:
            if reports or end != start:
                raise SystemExit(f"{name} failed to return silently to the initial word")
            result = f"silent return at {c.steps}"
        else:
            if reports != [c.report] or end != "b":
                raise SystemExit(f"{name} failed the report or halt check")
            step, value = c.report
            result = f"report {value} at {step}, halt on b at {c.steps}"
        print(f"{name} ({c.length} letters) {result}", flush=True)
    if args.lean:
        check_lean(words)


if __name__ == "__main__":
    main()
