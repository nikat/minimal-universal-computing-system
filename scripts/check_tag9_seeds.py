"""Compare the Lean-generated words with the independent gate-level examples."""
import argparse
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "experiments" / "tag9" / "examples"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true",
                        help="check all seven literal traces in checks.txt")
    args = parser.parse_args()
    cmd = ["lake", "env", "lean", "-s", "65536", "--run", "lean/Examples/Seeds.lean"]
    if args.extended:
        cmd.append("--extended")
    result = subprocess.check_output(cmd, cwd=ROOT)
    remaining = {p.stem: p for p in EXAMPLES.glob("*.txt")}
    for row in result.splitlines(keepends=True):
        label, word = row.split(b" ", 1)
        name = label.decode("ascii")
        if name not in remaining:
            raise SystemExit(f"Unknown or repeated case {name!r}")
        if word != remaining.pop(name).read_bytes():
            raise SystemExit(f"Queue mismatch in {name}")
        print(f"{name:5} {len(word.rstrip()):6} letters OK")
    if remaining:
        raise SystemExit(f"Missing cases {sorted(remaining)}")


if __name__ == "__main__":
    main()
