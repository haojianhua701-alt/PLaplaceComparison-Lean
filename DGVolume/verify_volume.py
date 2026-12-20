"""Build the entire local Bishop–Gromov dependency tree and audit the imported result."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TARGET = "DifferentialGeometry.Geometry.Comparison.Volume.BishopGromov"
NAME = "DifferentialGeometry.Geometry.Comparison.Volume.localBishopGromov_absolute_upper"
ORIGINAL_MANIFEST = "bd20bca291c8ea76d7a465108954961db9318454115aa8e80e5fc7ac4b7594dc"


def source_modules():
    inventory = ROOT / "files.sha256"
    if sha256(inventory.read_bytes()).hexdigest() != ORIGINAL_MANIFEST:
        sys.exit("The upstream source inventory has changed.")
    entries = {}
    for line in inventory.read_text(encoding="utf-8").splitlines():
        expected, filename = line.split("  ", 1)
        source = (ROOT / filename).read_bytes()
        if sha256(source).hexdigest() != expected:
            sys.exit(f"Source does not match the inventory in {filename}")
        if filename.endswith(".lean"):
            imports = re.findall(r"(?m)^(?:public )?(?:meta )?import (?:all )?"
                                 r"(DifferentialGeometry\.[\w.]+)", source.decode("utf-8"))
            entries[filename[:-5].replace("/", ".")] = imports
    actual = {p.relative_to(ROOT).as_posix()[:-5].replace("/", ".")
              for p in (ROOT / "DifferentialGeometry").rglob("*.lean")}
    if actual != set(entries) or len(actual) != 992:
        sys.exit("The local DifferentialGeometry source set has changed.")
    pending, reached = [TARGET], set()
    while pending:
        name = pending.pop()
        if name in reached:
            continue
        reached.add(name)
        pending.extend(entries[name])
    if reached != actual:
        sys.exit("The target does not reach every file in the inventory.")
    print(f"Verified {len(reached)} source modules in the dependency tree.", flush=True)
    return reached


def package_override(companion):
    original = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    other = json.loads((companion / "lake-manifest.json").read_text(encoding="utf-8"))
    pins = {p["name"]: p.get("rev") for p in other["packages"]}
    rows = []
    for p in original["packages"]:
        name = p["name"]
        path = (companion / other["packagesDir"] / name).resolve()
        if pins.get(name) != p["rev"] or not (path / p["configFile"]).is_file():
            sys.exit(f"Companion package unavailable or different pin for {name}")
        rows.append(dict(type="path", name=name, dir=path.as_posix(), scope=p["scope"],
                         configFile=p["configFile"], manifestFile=p["manifestFile"],
                         copy=False, inherited=p["inherited"]))
    out = ROOT / ".lake" / "shared-mathlib.json"
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(dict(version=original["version"], packages=rows)), encoding="utf-8")
    return f"--packages={out}"


def products(names):
    compiled = ROOT / ".lake/build/lib/lean"
    missing = []
    for name in sorted(names):
        path = compiled / name.replace(".", "/")
        for suffix in (".olean", ".trace"):
            file = path.with_suffix(suffix)
            if not file.is_file() or not file.stat().st_size:
                missing.append(str(file.relative_to(compiled)))
    if missing:
        sys.exit(f"Missing {len(missing)} build products. First missing file is {missing[0]}")
    print(f"Found Lean objects and Lake traces for all {len(names)} modules.", flush=True)


def check_report(out):
    pat = "^'" + re.escape(NAME) + r"' depends on axioms: \[([^\]]*)\]"
    matches = re.findall(pat, out, re.M)
    if len(matches) != 1:
        sys.exit("Missing or ambiguous axiom report for the selected theorem.")
    deps = {x.strip() for x in matches[0].split(",")}
    if deps - {"propext", "Classical.choice", "Quot.sound"}:
        sys.exit(f"Unexpected axiom dependencies in {NAME}")
    print("Axiom check passed for the selected Bishop–Gromov theorem.", flush=True)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--companion", type=Path, help="Reuse a checkout of the pinned Mathlib packages.")
    options = args.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    names = source_modules()
    cmd = ["lake"]
    if options.companion:
        cmd.append(package_override(options.companion.resolve()))
    subprocess.run([*cmd, "--fail-fast", "build", TARGET], cwd=ROOT, check=True)
    products(names)
    result = subprocess.run([*cmd, "env", "lean", "CheckVolume.lean"], cwd=ROOT, check=True,
                            stdout=subprocess.PIPE, encoding="utf-8")
    print(result.stdout, end="")
    check_report(result.stdout)
    (ROOT / "checked-volume.txt").write_text(result.stdout, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
