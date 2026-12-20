"""Generate two Lean compilation units from the same dependency-ordered sources.

Only import headers and scope boundaries change. The body of every local
module is copied verbatim, including its private theorems. The resulting
artifact checks the proofs together, not the sufficiency of each original
module's imports in isolation.
"""
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake/combined"
HEADER = "@[expose] public section"
CORE = "PLaplaceCombined"
TARGET = "PLaplaceApplications"
APPLICATIONS = {
    "GreenFlux", "HeightExtension", "SpectralTest", "Intrinsic", "GlobalWeak",
    "GradientBound", "Segment", "ManifoldSpectrum", "MeasurableApprox", "GradientEnergy",
    "PolarComparison", "PolarVolume", "WeakTransform", "IntrinsicGreen",
}


def write(name, source):
    path = OUT / name
    data = source.encode("utf-8")
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)
    return str(path.relative_to(ROOT))


def generate(files):
    OUT.mkdir(parents=True, exist_ok=True)
    modules = {p.stem: p for p in files}
    done, active, imports = {}, set(), {}
    prefix = "PLaplaceComparison."

    def visit(key):
        if key in done:
            return
        if key in active:
            raise ValueError("Import cycle at " + key)
        active.add(key)
        src = modules[key].read_text(encoding="utf-8")
        head, body = src.split(HEADER)
        if not head.startswith("module\n"):
            raise ValueError("Expected a module header in " + key)
        for line in head.splitlines()[1:]:
            if not line.strip():
                continue
            match = re.fullmatch(r"public import (\S+)", line)
            if not match:
                raise ValueError(f"Unsupported header in {key}: {line}")
            dep = match.group(1)
            if dep.startswith(prefix):
                visit(dep[len(prefix):])
            else:
                imports[dep] = None
        done[key] = body
        active.remove(key)

    def emit(name, bodies):
        header = ["module", "", *("public import " + k for k in imports), "", HEADER, ""]
        chunks = ["\n".join(header)]
        for key, body in bodies.items():
            chunks.extend([f"\n-- PLaplaceComparison/{key}.lean\nsection\n", body, "\nend\n"])
        source = "".join(chunks)
        write(name + ".lean", source)
        print(f"{name}: {len(bodies)} bodies. SHA-256 {sha256(source.encode()).hexdigest()}",
              flush=True)

    for key in sorted(set(modules) - APPLICATIONS):
        visit(key)
    main = set(done)
    if not main or main.intersection(APPLICATIONS):
        raise ValueError("Core modules must be independent of the applications")
    emit(CORE, done)
    imports.clear()
    imports[CORE] = None
    for key in sorted(set(modules) - main):
        visit(key)
    if set(done) != set(modules) or len(done) != len(files):
        raise ValueError("Incomplete or duplicate set of Lean sources")
    emit(TARGET, {key: src for key, src in done.items() if key not in main})
    tests = []
    for name in ["Audit.lean", "paper/Numbered.lean"]:
        text = (ROOT / name).read_text(encoding="utf-8")
        original = "import PLaplaceComparison\n"
        if text.count(original) != 1:
            raise ValueError("Cannot identify unique import in " + name)
        tests.append(write(Path(name).name, text.replace(original, f"import {TARGET}\n")))
    return tests
