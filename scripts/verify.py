"""Check the manuscript snapshot, build Lean and audit its imported declarations."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PAPER = "2ac77cd4f8cb80fad319a05bf12975344dd4d3b711a5664fa0c4b0aa12eafa6d"


def run(*args):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def main():
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    if sha256((ROOT / "paper/PLaplaceComparison.pdf").read_bytes()).hexdigest() != PAPER:
        sys.exit("The PDF differs from the snapshot used for the proof guide.")
    files = sorted((ROOT / "PLaplaceComparison").glob("*.lean"))
    root_imports = (ROOT / "PLaplaceComparison.lean").read_text(encoding="utf-8").splitlines()
    public = 0
    for path in files:
        if f"import PLaplaceComparison.{path.stem}" not in root_imports:
            sys.exit(f"Missing root import for {path.name}")
        source = path.read_text(encoding="utf-8")
        public += len(re.findall(r"^(?:theorem|lemma) ", source, re.M))
    if not files:
        sys.exit("No companion modules found.")
    print(f"{len(files)} source modules, {public} public theorem/lemma declarations.", flush=True)
    run("lake", "build")
    run("lake", "env", "lean", "Audit.lean")
    run("lake", "env", "lean", "paper/Numbered.lean")
    print("Checks completed. For the mathematical scope see VERIFICATION.md.")


if __name__ == "__main__":
    main()
