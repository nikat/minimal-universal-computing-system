#!/usr/bin/env python3
"""Build the source package with Lean 4.19.0 and replay the project modules."""
import argparse
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
REV = "036871664d88f11c25dac57dd04065dcdbe771f2"
BASE = f"https://raw.githubusercontent.com/wraitii/tag-systems/{REV}/lean/"
DEP = {
    "SixSymbol.lean": "253c850817d821fc87c1306db1dc530eabbe8f408ed9d4cfdd0ecdfd4e345f48",
    "ReversibleCounter.lean": "2b18c08aec8384892a9b69139b2aff670a7faadd28542e8f933ed8a5750a0f62",
}

def get_dep(name, expected):
    f = ROOT / name
    if f.exists():
        data = f.read_bytes()
    else:
        print("Getting", BASE + name, flush=True)
        with urlopen(BASE + name, timeout=60) as response:
            data = response.read()
    if sha256(data).hexdigest() != expected:
        raise SystemExit(f"{name} has a different SHA-256. Stopping without overwriting the file.")
    if not f.exists():
        with f.open("xb") as handle:
            handle.write(data)
    print("SHA-256 OK", name, flush=True)

def command(*args):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--smoke", action="store_true", help="also cross-check the Tag10, Tag12 and Tag13 example queues")
    p.add_argument("--deps-only", action="store_true", help="just verify or obtain the two sources")
    args = p.parse_args()
    for name, digest in DEP.items():
        get_dep(name, digest)
    if not args.deps_only:
        command("lake", "env", "lean", "--version")
        command("lake", "build")
        command("lake", "env", "lean", "--run", "Replay.lean")
        if args.smoke:
            command(sys.executable, "smoke.py")
            command(sys.executable, "../experiments/tag12/check_lean.py")
            command(sys.executable, "../experiments/tag10/check_lean.py")

if __name__ == "__main__":
    main()
