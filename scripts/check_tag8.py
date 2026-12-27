"""Rebuild the seven Tag8 examples using archived schedules or compact clocks."""
import argparse
from difflib import unified_diff
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "experiments" / "tag8"
NAMES = ("one", "zero", "inc", "dec", "skip", "loop", "late")


def compare(name, actual, selected=None):
    expected = (SOURCE / name).read_text(encoding="utf-8")
    if selected is not None:
        expected = "".join(line for line in expected.splitlines(keepends=True)
                           if line.split()[0] in selected)
    if expected != actual:
        raise SystemExit("".join(unified_diff(
            expected.splitlines(keepends=True), actual.splitlines(keepends=True),
            fromfile=name, tofile="reproduced")))
    print(f"Matched {name}", flush=True)


def check_lean(work, compact):
    if compact:
        schedules = "--compact"
        expected = {name: (work / "compact" / (name + ".txt")).read_bytes() for name in NAMES}
    else:
        schedules = work / "schedules.txt"
        subprocess.run([sys.executable, "-B", "-E", SOURCE / "fast.py", "--schedules", schedules],
                       cwd=work, check=True)
        with ZipFile(SOURCE / "examples.zip") as archive:
            expected = {name: archive.read(f"examples/{name}.txt") for name in NAMES}
    cmd = ["lake", "env", "lean", "-s", "65536", "--run", "lean/Examples/EightSeeds.lean",
           schedules]
    result = subprocess.check_output(cmd, cwd=ROOT)
    for row in result.splitlines(keepends=True):
        label, word = row.split(b" ", 1)
        name = label.decode("ascii")
        if name not in expected:
            raise SystemExit(f"Unexpected or repeated input {name!r}")
        if expected.pop(name) != word:
            raise SystemExit(f"Lean encoder disagrees for {name}")
    if expected:
        raise SystemExit(f"Missing cases {sorted(expected)}")
    print("Matched all seven initial words in Lean", flush=True)


def check_compact(log, run):
    """Compare every literal observation and check full queue equality for loop."""
    if tuple(row.split()[0] for row in log.splitlines()) != NAMES:
        raise SystemExit("Unexpected set or order of compact inputs")
    for row in log.splitlines():
        name, length, _, report, value, steps, end = row.split()
        path = f"compact/{name}.txt"
        actual = run("./replay", path, steps)
        if end == "cycle":
            expected = f"{path} steps {steps} length {length} cycle\n"
        else:
            expected = (f"{path} report {value} at {report}\n"
                        f"{path} steps {steps} length 1 final b\n")
        if re.sub(r" peak [0-9]+", "", actual) != expected:
            raise SystemExit(f"Literal replay disagrees for {name}\n{actual}")
    print("Matched six compact halts and an exact silent return for loop in C++")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--compact", action="store_true",
                       help="check the compact examples, including a full lap of loop")
    modes.add_argument("--extended", action="store_true",
                       help="include all six finite runs and a billion steps of loop")
    parser.add_argument("--lean", action="store_true",
                        help="after lake build, check the seven words and one trace in Lean")
    args = parser.parse_args()
    if args.extended and args.lean:
        parser.error("--extended and --lean are separate checks")
    with TemporaryDirectory(prefix="tag8-") as tmp:
        work = Path(tmp)

        def run(*cmd):
            return subprocess.check_output(cmd, cwd=work, text=True)

        if args.compact:
            log = run(sys.executable, "-B", "-E", SOURCE / "compact.py", "--write", "compact")
            compare("compact.txt", log)
        if args.lean:
            return check_lean(work, args.compact)

        compiler = shutil.which("c++")
        if not compiler:
            raise SystemExit("Install a C++17 compiler")
        run(compiler, "-std=c++17", "-O3", SOURCE / "replay.cpp", "-o", work / "replay")
        if args.compact:
            return check_compact(log, run)

        for script, log in (("verify", "checks"), ("periods", "periods"),
                            ("alignment", "alignment")):
            compare(log + ".txt", run(sys.executable, "-B", "-E", SOURCE / (script + ".py")))
        run(sys.executable, "-B", "-E", SOURCE / "fast.py")
        with ZipFile(SOURCE / "examples.zip") as archive:
            paths = {f"examples/{name}.txt" for name in NAMES}
            if sorted(archive.namelist()) != sorted(paths):
                raise SystemExit("Unexpected set of archived words")
            for path in sorted(paths):
                if archive.read(path) != (work / path).read_bytes():
                    raise SystemExit(f"Encoder disagrees with the archive for {path}")
        print("Matched all seven initial words", flush=True)

        names = NAMES if args.extended else ("one",)
        logs = []
        for name in names:
            limit = 1_000_000_000 if name == "loop" else 6_000_000_000
            logs.append(run(work / "replay", f"examples/{name}.txt", str(limit)))
        compare("literal.txt", "".join(logs), {f"examples/{name}.txt" for name in names})
        finite = [name for name in names if name != "loop"]
        compare("sweeps.txt", run(sys.executable, "-B", "-E", SOURCE / "sweeps.py", *finite),
                finite)


if __name__ == "__main__":
    main()
