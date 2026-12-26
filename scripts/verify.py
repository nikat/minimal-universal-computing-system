"""Run Lake Comparator with the three Palomar kernels in a fresh build tree."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    root = Path(__file__).resolve().parents[1]
    if not shutil.which("bwrap"):
        raise SystemExit("Install bubblewrap on Linux to run the sandboxed checks.")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=root, text=True).strip()
    binaries = Path(prefix) / "bin"
    config = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
    if "external_kernels" in config or "enable_nanoda" in config:
        raise SystemExit("Keep local kernel settings out of comparator.json.")
    config["external_kernels"] = {
        "nanoda": [str(binaries / "nanoda_bin")],
        "con-ron": [str(binaries / "con-ron")],
    }
    with tempfile.TemporaryDirectory(prefix="tag10-") as tmp:
        project = Path(tmp) / "project"
        project.mkdir()
        for path in [root / "lean-toolchain", root / "lakefile.toml",
                     root / "lake-manifest.json", *root.glob("*.lean")]:
            shutil.copyfile(path, project / path.name)
        shutil.copytree(root / "Tag10", project / "Tag10")
        local = Path(tmp) / "kernels.json"
        local.write_text(json.dumps(config), encoding="utf-8")
        check = subprocess.run([binaries / "lake", "comparator", "--config", local],
                               cwd=project)
        raise SystemExit(check.returncode)


if __name__ == "__main__":
    main()
