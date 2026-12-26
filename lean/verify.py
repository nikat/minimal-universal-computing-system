#!/usr/bin/env python3
"""Reproduce the Lean 4.19 proofs at the exact revision cited in the v2 paper."""
import argparse
import io
from pathlib import Path
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
REVISION = "489a3de1283cdcf0059202e9a7647d4dc225ad60"
REPOSITORY = "https://github.com/nikat/minimal-universal-computing-system.git"
CACHE = ROOT / ".lake" / "legacy"
PROJECT = CACHE / "lean"


def restore():
    # A full clone already contains the paper commit. In a shallow clone
    # or source distribution, get that one commit without moving any refs.
    git = ["git", "-C", str(ROOT)]
    probe = subprocess.run([*git, "cat-file", "-e", REVISION + "^{commit}"],
                           stderr=subprocess.DEVNULL)
    if probe.returncode:
        mirror = CACHE / "objects.git"
        if not mirror.exists():
            subprocess.run(["git", "init", "--bare", "--quiet", mirror], check=True)
        git = ["git", "-C", str(mirror)]
        if subprocess.run([*git, "cat-file", "-e", REVISION + "^{commit}"],
                          stderr=subprocess.DEVNULL).returncode:
            subprocess.run([*git, "fetch", "--depth=1", "--no-tags", REPOSITORY, REVISION],
                           check=True)
    data = subprocess.check_output([*git, "archive", "--format=zip", REVISION, "lean"])
    with zipfile.ZipFile(io.BytesIO(data)) as sources:
        for entry in sources.infolist():
            if entry.is_dir():
                continue
            path = CACHE / entry.filename
            contents = sources.read(entry)
            if not path.exists() or path.read_bytes() != contents:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(contents)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--smoke", action="store_true", help="also compare all 13 example inputs")
    group.add_argument("--deps-only", action="store_true", help="only prepare the original sources")
    args = parser.parse_args()
    if args.smoke and not __debug__:
        parser.error("run the example checks with Python assertions enabled")
    print("Preparing Lean 4.19.0 at", REVISION, flush=True)
    restore()
    flags = ["--deps-only"] if args.deps_only else []
    subprocess.run([sys.executable, "verify.py", *flags], cwd=PROJECT, check=True)
    if args.smoke:
        subprocess.run([sys.executable, "smoke.py"], cwd=PROJECT, check=True)
        for name in ("tag12", "tag10"):
            script = ROOT / "experiments" / name / "check_lean.py"
            subprocess.run([sys.executable, script], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
