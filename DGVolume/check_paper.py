"""Compile the paper modules against the two checked libraries, then audit them."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

from verify_volume import ROOT, products, source_modules, check_report

COMPANION = ROOT.parent
OBJECTS = ROOT / ".lake/build/lib/lean"
AUDITS = ("CheckObstruction", "CheckBall", "CheckEstimates", "CheckDensity", "CheckBochner",
          "CheckCurvature", "CheckHeights", "CheckEnvelope", "CheckSlopes", "CheckLocal",
          "CheckContinuation", "CheckRigidity", "CheckSource")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def read(name):
    return (ROOT / (name + ".lean")).read_text(encoding="utf-8")


def modules():
    names = {p.stem for p in ROOT.glob("*.lean") if not p.stem.startswith("Check")}
    graph = {}
    for name in sorted(names):
        src = read(name)
        if re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b", src):
            sys.exit(f"Review placeholder, axiom or unchecked code in {name}")
        graph[name] = [s for s in re.findall(r"(?m)^(?:public )?import ([\w.]+)$", src)
                       if s in names]
    todo = set()
    ordered = []

    def visit(name):
        if name in ordered:
            return
        if name in todo:
            sys.exit(f"Dependency cycle through {name}")
        todo.add(name)
        for dep in graph[name]:
            visit(dep)
        todo.remove(name)
        ordered.append(name)

    for name in graph:
        visit(name)
    return ordered, graph


def report(name, raw):
    raw = raw.replace("\r\n", "\n")
    if re.search(r"(?mi)\b(?:error|warning|sorryAx)\b", raw):
        sys.exit(f"Diagnostics in {name}")
    names = set(re.findall(r"(?m)^#print axioms ([\w.]+)$", read(name)))
    deps = re.findall(r"(?m)^'([^']+)' depends on axioms: \[([^\]]*)\]", raw)
    if not names or len(names) != len(deps) or names != {n for n, _ in deps}:
        sys.exit(f"Incorrect statement list in {name}")
    for n, ax in deps:
        unexpected = {x.strip() for x in ax.split(",")} - STANDARD
        if unexpected:
            sys.exit(f"Unexpected axiom in {n} {unexpected}")
    checked = set(re.findall(r"(?m)^Checked (\w+) \(\d+ declarations\)", raw))
    if not checked or f"Axiom audit passed for {len(checked)} modules" not in raw:
        sys.exit(f"No module audit for {name}")
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inside", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--audit-only", action="store_true",
                        help="Inspect existing local build products and rerun the Lean audits.")
    parser.add_argument("--reports", action="store_true",
                        help="Check saved reports and sources only. Does not run Lean.")
    opt = parser.parse_args()
    if not opt.inside and not opt.reports:
        if not opt.audit_only:
            imports = sorted({name for file in ROOT.glob("*.lean")
                              for name in re.findall(r"(?m)^(?:public )?import (TauCeti\.[\w.]+)$",
                                                     file.read_text(encoding="utf-8"))})
            subprocess.run(["lake", "build", *imports],
                           cwd=COMPANION, check=True)
        subprocess.run(["lake", "env", sys.executable, "-X", "utf8", str(Path(__file__).resolve()),
                        "--inside", *sys.argv[1:]], cwd=COMPANION, check=True)
        return
    geometry = source_modules()
    check_report((ROOT / "checked-volume.txt").read_text(encoding="utf-8"))
    ordered, graph = modules()
    if not opt.reports:
        products(geometry)
        dirs = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
        os.environ["LEAN_PATH"] = os.pathsep.join([str(OBJECTS), *dirs])
        os.environ["LEAN_NUM_THREADS"] = "1"
        version = subprocess.check_output(["lean", "--version"], text=True)
        if "version 4.36.0," not in version:
            sys.exit("Expected Lean 4.36.0")
        print(version.strip(), flush=True)
        for core in ("PLaplaceCombined", "PLaplaceApplications"):
            if not (COMPANION / ".lake/build/lib/lean" / (core + ".olean")).is_file():
                sys.exit("Run python scripts/verify.py --combined in PLaplaceComparison-Lean first.")
        cmd = ["lean", "-j1", "-R", ".", "-DElab.async=false", "-DautoImplicit=false",
               "-DwarningAsError=true"]
        for name in ordered:
            obj = OBJECTS / (name + ".olean")
            if opt.audit_only:
                inputs = [ROOT / (name + ".lean")] + [OBJECTS / (d + ".olean") for d in graph[name]]
                if not obj.is_file() or any(obj.stat().st_mtime < p.stat().st_mtime for p in inputs):
                    sys.exit(f"Recompile {name} before using --audit-only")
                continue
            print("Checking", name, flush=True)
            subprocess.run([*cmd, "-o", str(obj), name + ".lean"], cwd=ROOT, check=True)
    checked = set()
    for name in AUDITS:
        output = ROOT / (name + ".txt")
        if opt.reports:
            text = output.read_text(encoding="utf-8")
        else:
            text = subprocess.check_output([*cmd, name + ".lean"], cwd=ROOT, encoding="utf-8")
        checked.update(report(name, text))
        if not opt.reports:
            output.write_text(text, encoding="utf-8", newline="\n")
    missing = set(ordered).symmetric_difference(checked)
    if missing:
        sys.exit(f"Mismatch between checked and local modules {sorted(missing)}")
    files = sorted(ROOT / (s + ".lean") for s in [*ordered, *AUDITS])
    data = "".join(sha256(f.read_bytes()).hexdigest() + "  " + f.name + "\n" for f in files)
    inventory = ROOT / "paper-modules.sha256"
    if opt.reports:
        if inventory.read_text(encoding="utf-8") != data:
            sys.exit("Source inventory mismatch")
        print(f"Checked reports for {len(checked)} local modules. Lean was not run.")
    else:
        inventory.write_text(data, encoding="utf-8", newline="\n")
        print(f"Lean axiom audits passed for {len(checked)} local modules.")


if __name__ == "__main__":
    main()
