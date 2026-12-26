"""Check the exact seven Lean gate inputs against both Python encoders and the archive."""
from pathlib import Path
from subprocess import check_output

from crosscheck import zeta_encode
from verify import cases, check_case


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    root = Path(__file__).resolve().parent
    words = check_output(
        ["lake", "env", "lean", "-s", "65536", "--run", "Smoke10.lean"],
        cwd=root.parent.parent / ".lake" / "legacy" / "lean", text=True,
    ).splitlines()
    for (name, (program, _, _)), word in zip(cases.items(), words, strict=True):
        archived = (root / "examples" / (name + ".txt")).read_text().strip()
        if not (word == program.encode() == zeta_encode(program) == archived):
            raise ValueError(f"Tag10 input mismatch for {name}")
        print("Tag10", end=" ")
        check_case(name, slow=name == "return1")


if __name__ == "__main__":
    main()
