# Sharp gradient bounds and conformal curvature comparison for $p$-Laplace equations

**Yu-Zhao Wang and Jian-Hua Hao**

[Manuscript (PDF)](paper/PLaplaceComparison.pdf) · [Proof guide](VERIFICATION.md) · [Lean statement index](paper/Numbered.lean) · [Axiom audit](Audit.lean) · [Check output](paper/checked-statements.txt)

This repository contains a **partial Lean 4 formalization** of the accompanying manuscript. The paper studies positive solutions of

$$
-\Delta_p u=f(u),\qquad \operatorname{Ric}_g\geq -(n-1)K^2 g .
$$

The Lean development covers selected arguments in real analysis, radial comparison, finite-dimensional algebra and metric geometry. It contains seven source modules and 87 public theorem and lemma declarations. A single manuscript proof may use many such declarations. The seven main PDE and geometry theorems still require analytic or geometric inputs. [The coverage table](VERIFICATION.md#coverage-by-manuscript-number) records these dependencies for all 41 numbered results.

## Where to start

| Question | Manuscript | Lean source |
| --- | --- | --- |
| When does a strict dilation gap control growth at every scale? | Theorems 1.1–1.2 | [Scale](PLaplaceComparison/Scale.lean) |
| What does equality in the tangential trace inequality imply? | Lemmas 2.1, 2.3 and 3.1 | [Bochner](PLaplaceComparison/Bochner.lean) |
| How does equality at the pole produce a regular contact? | Theorem 1.3, Lemmas 4.5–4.6 | [Contact](PLaplaceComparison/Contact.lean) |
| Where does the factor $1/n$ in the integral estimate come from? | Corollary 1.1, Lemma 4.9 | [Flux](PLaplaceComparison/Flux.lean) |
| When is the supremum of the radial logarithmic slope a maximum? | Theorem 1.4 | [Peak](PLaplaceComparison/Peak.lean) |
| How does the Pohozaev identity identify the critical source? | Theorem 1.5, Lemma 4.11 | [Critical](PLaplaceComparison/Critical.lean) |
| Why is $p=2$ a threshold for the hyperbolic ball comparison? | Theorems 1.6–1.7 | [Conformal](PLaplaceComparison/Conformal.lean) |

## Reproduce the checks

Use Git and [Elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) selects Lean **4.19.0**. The [Lake manifest](lake-manifest.json) pins Mathlib to [c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and records the transitive dependencies.

```sh
git clone https://github.com/haojianhua701-alt/PLaplaceComparison-Lean.git
cd PLaplaceComparison-Lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean paper/Numbered.lean
```

After fetching the cache, `python scripts/verify.py` runs the three checks and verifies the PDF fingerprint and root imports. The script uses only the Python standard library. A complete Mathlib cache is optional. To limit the download, pass the module names imported by the seven source files to `lake exe cache get`.

[Audit.lean](Audit.lean) inspects all companion theorems and their transitive axiom dependencies. It rejects project axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. [Numbered.lean](paper/Numbered.lean) prints the types of selected declarations so that readers can compare their hypotheses with the paper.

## Manuscript and attribution

The [41-page manuscript](paper/PLaplaceComparison.pdf) is the reference for the numbering in this repository. The [proof guide](VERIFICATION.md) describes an alternative argument for the radial critical case. The authors of the paper are credited above. OpenAI Codex assisted in writing and checking this Lean companion. The manuscript contains its own disclosure.
