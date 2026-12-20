"""Check the model normalization against the built companion using its Lake environment."""
from verify_volume import source_modules, products
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
COMPANION = ROOT.parent
ARTIFACTS = ROOT / ".lake/build/lib/lean"
FILES = ("ModelTransfer",)


def main():
    if "--inside" not in sys.argv:
        if not (COMPANION / ".lake/build/lib/lean/PLaplaceApplications.olean").is_file():
            sys.exit("First run python scripts/verify.py --combined in the adjacent companion.")
        subprocess.run(["lake", "env", sys.executable, "-X", "utf8", str(Path(__file__).resolve()),
                        "--inside"], check=True, cwd=COMPANION)
        return
    products(source_modules())
    dirs = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    os.environ["LEAN_PATH"] = os.pathsep.join([str(ARTIFACTS), *dirs])
    os.environ["LEAN_NUM_THREADS"] = "1"
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.36.0," not in version:
        sys.exit("Unexpected Lean version")
    print(version.strip(), flush=True)
    for f in FILES:
        obj = ARTIFACTS / (f + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        print("Compiling", f, flush=True)
        subprocess.run(["lean", "-j1", "-R", ".", "-DautoImplicit=false", "-DElab.async=false",
                        "-DwarningAsError=true", "-o", str(obj), f + ".lean"], cwd=ROOT, check=True)
    result = subprocess.run(["lean", "-j1", "CheckTransfer.lean"], cwd=ROOT, check=True,
                            stdout=subprocess.PIPE, encoding="utf-8")
    print(result.stdout, end="")
    rows = re.findall(r"^'PLaplace\.VolumeTransfer\.(\w+)' depends on axioms: \[([^\]]*)\]",
                      result.stdout, re.M)
    names = {"model_radius", "model_volume", "model_coefficient", "closed_volume",
             "spectral_of_open_model"}
    if {name for name, _ in rows} != names or len(rows) != 5:
        sys.exit("Unexpected statement index")
    for name, deps in rows:
        if {a.strip() for a in deps.split(",")} - {"propext", "Classical.choice", "Quot.sound"}:
            sys.exit(f"Unapproved axiom dependency in {name}")
    print("All five transfer declarations passed. The Ricci derivation is checked in CheckObstruction.lean.")


if __name__ == "__main__":
    main()
