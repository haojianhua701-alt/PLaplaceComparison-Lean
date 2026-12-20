"""Check the manuscript snapshot, build Lean and audit its imported declarations."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PAPER = "fa59d0c83b9d1a4fd035d1c4a0494c32d9e35717570a9208b4262bc005bd4984"


def run(*args):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def check_dependencies():
    pin = "leanprover/lean4:v4.36.0"
    if (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() != pin:
        sys.exit("Unexpected Lean toolchain pin.")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    if "version 4.36.0," not in version:
        sys.exit("Use the toolchain in lean-toolchain. Found " + version)
    print(version, flush=True)
    packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    mathlib = next(p for p in packages if p["name"] == "mathlib")
    if mathlib["rev"] != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
        sys.exit("Mathlib does not match the Tau Ceti snapshot.")
    vendor = ROOT / "vendor"
    raw = (vendor / "files.sha256").read_bytes().replace(b"\r\n", b"\n")
    if sha256(raw).hexdigest() != "1b2e3c95f14303136a6cad5828d2ec61baca7ee1cbf6fb6c91e82a801a6f0d6d":
        sys.exit("Tau Ceti hash manifest changed.")
    extra = (vendor / "geometry.sha256").read_bytes().replace(b"\r\n", b"\n")
    if sha256(extra).hexdigest() != "624aec04b9fc0c366d0acd276342d51385d2f06fa33e21250e036eeb5e90abd3":
        sys.exit("Tau Ceti geometry manifest changed.")
    raw = raw.rstrip(b"\n") + b"\n" + extra
    entries = {}
    for line in raw.decode("utf-8").splitlines():
        digest, name = line.split(None, 1)
        if name in entries:
            sys.exit("Duplicate vendor entry: " + name)
        entries[name] = digest
    if set(entries) != {p.relative_to(vendor).as_posix() for p in (vendor / "TauCeti").rglob("*.lean")}:
        sys.exit("Unexpected or missing Tau Ceti sources.")
    for name, digest in entries.items():
        if sha256((vendor / name).read_bytes()).hexdigest() != digest:
            sys.exit("Tau Ceti source mismatch: " + name)
    print(f"Verified {len(entries)} vendored Tau Ceti files.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--combined", action="store_true",
                        help="Compile all module bodies together to avoid reloading dependencies.")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    check_dependencies()
    if sha256((ROOT / "paper/PLaplaceComparison.pdf").read_bytes()).hexdigest() != PAPER:
        sys.exit("The PDF differs from the snapshot used for the proof guide.")
    files = sorted((ROOT / "PLaplaceComparison").glob("*.lean"))
    root_imports = (ROOT / "PLaplaceComparison.lean").read_text(encoding="utf-8").splitlines()
    public = 0
    for path in files:
        if f"public import PLaplaceComparison.{path.stem}" not in root_imports:
            sys.exit(f"Missing root import for {path.name}")
        source = path.read_text(encoding="utf-8")
        public += len(re.findall(r"^(?:theorem|lemma) ", source, re.M))
    if not files:
        sys.exit("No companion modules found.")
    print(f"{len(files)} source modules, {public} public theorem/lemma declarations.", flush=True)
    if args.combined:
        import combined
        tests = combined.generate(files)
        run("lake", "build", combined.TARGET)
    else:
        tests = ["Audit.lean", "paper/Numbered.lean"]
        run("lake", "build")
    for path in tests:
        run("lake", "env", "lean", path)
    print("Checks completed. For the mathematical scope see VERIFICATION.md.")


if __name__ == "__main__":
    main()
