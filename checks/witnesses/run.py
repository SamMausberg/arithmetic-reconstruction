"""Run the examples from the paper. Python 3.10+, no third-party packages."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent

def run(script, *args):
    path = ROOT / script
    print(f"\n--- {script} ---", flush=True)
    subprocess.run([sys.executable, "-B", str(path), *map(str, args)],
                   cwd=path.parent, check=True)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--all", action="store_true", help="also run long enumerations and arithmetic tests")
    a = p.parse_args()
    if not __debug__:
        raise SystemExit("Unset PYTHONOPTIMIZE and run without -O.")
    run("verify94.py")
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "rebuilt.json"
        run("verify_universal.py", 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 16, 24, 32, "--dump", path)
        if json.loads(path.read_text()) != json.loads((ROOT / "G922.json").read_text()):
            raise ValueError("Reconstructed G922 differs from supplied data")
        print("The reconstructed graph matches G922.json.", flush=True)
        run("haemers.py", "--save", d, "--sizes", 1, 2, 3, 5, 8)
        for name in ("G6.json", "G8.json"):
            if (ROOT / name).read_bytes() != (Path(d) / name).read_bytes():
                raise ValueError("Graph mismatch in " + name)
    run("check_corners.py")
    run("check_fibonacci.py")
    run("elliptic.py")
    run("prefix/replay.py")
    if a.all:
        run("elliptic_steps.py")
        run("curves/elliptic_fields.py")
        run("curves/chord_ideals.py")
        run("curves/chord_extension.py")
        run("three_subspaces.py")
        run("prefix/binary5_verify.py")
        run("tensor/verify.py")
        for path in sorted((ROOT / "arithmetic").glob("check_*.py")):
            run(path.relative_to(ROOT))
    print("\nAll selected finite checks passed.", flush=True)

if __name__ == "__main__":
    main()
