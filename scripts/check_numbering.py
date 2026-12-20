"""Compare the numbering in this manuscript's TeX and its Lean proof guide.

The TeX file is read locally. Only the document structure is compared.
This script does not assess the equivalence of mathematical statements.
"""
from collections import Counter
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
KINDS = "theorem|proposition|lemma|corollary"


def numbers(source):
    tex = re.sub(r"(?<!\\)%[^\n]*", "", source)
    tex = tex.split(r"\begin{document}", 1)[1].split(r"\end{document}", 1)[0]
    section = shared = corollary = 0
    events = re.finditer(r"\\section\{|\\begin\{(" + KINDS + r")\}", tex)
    for event in events:
        kind = event.group(1)
        if kind is None:
            section += 1
            shared = corollary = 0
            continue
        if kind == "corollary":
            corollary += 1
            number = corollary
        else:
            shared += 1
            number = shared
        yield f"{kind.capitalize()} {section}.{number}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tex", type=Path)
    args = parser.parse_args()
    actual = list(numbers(args.tex.read_text(encoding="utf-8-sig")))
    guide = (ROOT / "VERIFICATION.md").read_text(encoding="utf-8")
    rows = [line.split("|") for line in guide.splitlines()
            if re.match(r"\| (Theorem|Proposition|Lemma|Corollary) \d+\.\d+ ", line)]
    expected = [row[1].strip() for row in rows]
    if actual != expected or not actual:
        raise SystemExit("Numbering differs. Compare the original source with VERIFICATION.md.")
    print(f"{len(actual)} numbered statements match in order.")
    print(dict(Counter(name.split()[0] for name in actual)))
    print("The guide records these statuses.")
    status = Counter()
    for row in rows:
        if row[3].strip() == "—":
            status["open"] += 1
        elif row[4].strip().startswith("Lipschitz tests."):
            status["Lipschitz tests"] += 1
        elif row[4].strip().startswith("Regular chart."):
            status["regular chart"] += 1
        elif re.match(r"^Complete\b", row[4].strip()):
            status["complete"] += 1
        else:
            status["partial"] += 1
    print(dict(status))


if __name__ == "__main__":
    main()
