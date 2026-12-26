"""Cross-check both Tag12 input formats against the literal Python simulator."""
from pathlib import Path
from subprocess import check_output

from verify import check


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    lean = Path(__file__).resolve().parents[2] / ".lake" / "legacy" / "lean"
    words = check_output(["lake", "env", "lean", "--run", "Smoke12.lean"],
                         cwd=lean, text=True).splitlines()
    cases = [(short, name) for short in (False, True) for name in ("id1", "inc")]
    for (short, name), word in zip(cases, words, strict=True):
        print("Tag12 short" if short else "Tag12 direct", end=" ")
        check(name, slow=True, short=short, lean_word=word)


if __name__ == "__main__":
    main()
