"""Cross-check guide labels against printed Lean signatures and axiom reports.

Run after verifying the main project and DGVolume. This is a consistency
check of saved reports. Only Lean checks the proofs. A human must check
that the statements correspond to the intended mathematical claims.
"""
from pathlib import Path
import subprocess
import sys
import re

ROOT = Path(__file__).resolve().parents[1]
DG = ROOT / "DGVolume"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
CLAIMS = {
    **{f"Lemma {n}": ["Manuscript.lemma_" + n.replace(".", "_")]
       for n in ("3.3", "3.4", "3.5", "4.2", "4.8", "4.9", "4.11", "5.2")},
    "Lemma 2.5": ["VolumeTransfer.lemma_2_5_smooth"],
    "Lemma 2.6": ["VolumeTransfer.lemma_2_6_nonneg_smooth"],
    "Proposition 3.6": ["Euclidean.proposition_3_6_necessary",
                        "Euclidean.proposition_3_6_exponential",
                        "VolumeTransfer.proposition_3_6_entire_smooth"],
    "Proposition 4.1": ["VolumeTransfer.proposition_4_1_smooth"],
    "Proposition 4.7": ["VolumeTransfer.proposition_4_7", "Rigidity.round_curve"],
    "Corollary 4.2": ["Manuscript.corollary_4_2", "Manuscript.corollary_4_2_power"],
}


def main():
    subprocess.run([sys.executable, "-X", "utf8", str(DG / "check_paper.py"), "--reports"],
                   check=True)
    rows = [line.split("|") for line in (ROOT / "VERIFICATION.md").read_text(encoding="utf-8").splitlines()
            if re.match(r"^\| (Theorem|Proposition|Lemma|Corollary) \d+\.\d+ ", line)]
    listed = [r[1].strip() for r in rows]
    if len(rows) != 41 or len(set(listed)) != 41:
        sys.exit("Expected 41 distinct statements in the guide.")
    complete = {r[1].strip() for r in rows if re.match(r"^Complete\b", r[4].strip())}
    if set(CLAIMS) != complete:
        sys.exit(f"Unmatched completion labels {sorted(set(CLAIMS) ^ complete)}")
    main_report = (ROOT / "paper/checked-statements.txt").read_text(encoding="utf-8")
    if "Audit passed for both combined modules" not in main_report or "Checks completed." not in main_report:
        sys.exit("Missing main Lean audit.")
    reports = [main_report]
    for path in sorted(DG.glob("Check*.txt")):
        report = path.read_text(encoding="utf-8")
        if "Axiom audit passed for" in report:
            reports.append(report)
    raw = "\n".join(reports)
    count = 0
    for label in listed:
        for suffix in CLAIMS.get(label, []):
            name = re.escape("PLaplace." + suffix)
            signatures = re.findall(rf"(?m)^{name}(?=\s|\.\{{|$)", raw)
            axioms = re.findall(rf"(?m)^'{name}' depends on axioms: \[([^\]]*)\]", raw)
            if not signatures or not axioms:
                sys.exit(f"Missing Lean signature or axiom list for {suffix}")
            for ax in axioms:
                extra = {a.strip() for a in ax.split(",")} - STANDARD
                if extra:
                    sys.exit(f"Unexpected axioms for {suffix} {sorted(extra)}")
            count += 1
    print(f"{len(complete)} completion labels linked to {count} Lean declarations.")
    print(f"{len(rows)-len(complete)} statements lack full proofs. This check did not run Lean.")


if __name__ == "__main__":
    main()
