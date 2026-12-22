# Sharp gradient bounds and conformal curvature comparison for $p$-Laplace equations

**Yu-Zhao Wang and Jian-Hua Hao**

[Manuscript (PDF)](paper/PLaplaceComparison.pdf) · [Scope of verification](VERIFICATION_SCOPE.md) · [Proof guide](VERIFICATION.md) · [Lean statement index](paper/Numbered.lean) · [Axiom audit](Audit.lean) · [Check output](paper/checked-statements.txt)

This repository contains a **partial Lean 4 formalization** of the accompanying manuscript. The paper studies positive solutions of

$$
-\Delta_p u=f(u),\qquad \operatorname{Ric}_g\geq -(n-1)K^2 g .
$$

**14 of 41 numbered results** have complete proofs in the formulations specified in the [proof guide](VERIFICATION.md#coverage-by-manuscript-number). All seven theorems in the introduction have outstanding steps. The [scope note](VERIFICATION_SCOPE.md) separates results cited from the literature, the hypotheses needed to apply them, and arguments specific to this paper. For example, Lean checks the passage from (4.3) to the global polar metric in Proposition 4.7. Deriving (4.3) from equality at one point still requires additional work.

| Scope | Count |
| --- | ---: |
| Complete radial results | 9 |
| Complete manifold results starting with the smooth weak formulation | 4 |
| Complete geometric implication from (4.3) in Proposition 4.7 | 1 |
| Differential computations with regular coordinate data | 4 |
| Other incomplete statements | 23 |

[Update history](CHANGELOG.md) · [Classical results and hypotheses](CLASSICAL_INPUTS.md) · [Working from the local estimates to rigidity](VERIFICATION.md#from-local-data-to-equality)

[Proposition 4.7](DGVolume/PoleStatement.lean) assumes the unit-gradient and Hessian equations on one nonempty regular component, as in the manuscript. It determines the pole and the global metric. [Theorem 1.3](DGVolume/SharpManifold.lean) starts earlier in the argument. The conditional proof derives the sharp estimates and equality case from local analytic data in the slope-controlled and $p>n$ branches. Applying that argument to every weak solution still requires constructing those data. See [the types of the local inputs](DGVolume/CheckSource.txt), [the continuation argument](DGVolume/CheckContinuation.txt) and [the geometry of contact](DGVolume/CheckRigidity.txt).

The radial results are Lemmas 3.3–3.5, 4.2, 4.8, 4.9, 4.11, 5.2 and Corollary 4.2. The local computations are Lemmas 2.1, 2.3, 3.1 and 3.2. For the last three, [WeakIdentities](PLaplaceComparison/WeakIdentities.lean) starts with the weak equation for the original unknown. [The manifold form of Lemma 2.1](DGVolume/NormalExtension.lean) constructs the chart and identifies its Ricci term with the curvature of the Levi-Civita connection. The proof starts with a scalar of class C³ at a regular point. For C¹ weak solutions, [RegularSecond](DGVolume/RegularSecond.lean) together with [VolumeConsequences](DGVolume/VolumeConsequences.lean) gives weak second derivatives locally in $L^2$ at regular points. The interior regularity argument up to C³ remains open.

The [geometry library](DGVolume/README.md) contains the proofs for Lemmas 2.5 and 2.6 and Propositions 3.6 and 4.1. The [smooth-test results](DGVolume/SmoothResults.lean) and the [nonnegative-source version of Lemma 2.6](DGVolume/ZeroSourceBall.lean) start with the weak identity on smooth compactly supported tests. The [extension theorem](DGVolume/ExtendTests.lean) proves that locally Lipschitz tests are admissible. The [audit](DGVolume/CheckDensity.txt) lists the resulting statements and their axiom dependencies. The Euclidean constructions use C¹ tests. The new proofs also include the necessity direction of Theorem 1.2, the annular lower bound and weighted point selection. Read [the statement checks](DGVolume/CheckObstruction.txt), [the geometric comparisons](DGVolume/CheckBall.txt) and [the analytic results](DGVolume/CheckEstimates.txt) to see the exact inputs and conclusions.

## Where to start

| Question | Manuscript | Lean source |
| --- | --- | --- |
| When does a strict dilation gap control growth at every scale? | Theorems 1.1–1.2 | [Scale](PLaplaceComparison/Scale.lean) |
| Where does Ricci curvature enter the differentiated flux? | Lemma 2.1 | [NormalRicci](PLaplaceComparison/NormalRicci.lean), [RegularPoint](PLaplaceComparison/RegularPoint.lean) |
| How is the linear comparison function obtained? | Lemma 2.2 | [Dirichlet](PLaplaceComparison/Dirichlet.lean) |
| How does the weak equation give a pointwise equation? | Sections 2 and 3 | [WeakDivergence](PLaplaceComparison/WeakDivergence.lean), [WeakChart](PLaplaceComparison/WeakChart.lean) |
| How does the weak equation give the corrected identity and the two contact estimates? | Lemmas 2.3, 3.1 and 3.2 | [WeakIdentities](PLaplaceComparison/WeakIdentities.lean) |
| Why does the weak equation give an integral inequality? | Lemma 2.5 | [Intrinsic](PLaplaceComparison/Intrinsic.lean), [GradientEnergy](PLaplaceComparison/GradientEnergy.lean) |
| How does polar volume growth control the spectral bound? | Proposition 4.1 | [PolarComparison](PLaplaceComparison/PolarComparison.lean), [PolarVolume](PLaplaceComparison/PolarVolume.lean), [ManifoldSpectrum](PLaplaceComparison/ManifoldSpectrum.lean) |
| Why does increasing the curvature parameter increase the model speed? | Corollary 4.2 | [StrictCurvature](DGVolume/StrictCurvature.lean), [audit](DGVolume/CheckCurvature.txt) |
| What happens at equal speed on a radial branch? | Theorem 1.3, radial case | [RadialSharp](DGVolume/RadialSharp.lean), [RadialConstants](DGVolume/RadialConstants.lean) |
| Which speeds occur at a common height? | Lemma 5.2 | [AllSlopes](DGVolume/AllSlopes.lean), [audit](DGVolume/CheckSlopes.txt) |
| Which large-height estimates hold uniformly for bounded curvature parameters? | Proposition 3.11 | [RangedProfiles](DGVolume/RangedProfiles.lean), [SuperBall](DGVolume/SuperBall.lean) |
| How is the height restriction enforced? | Corollary 4.1 | [HeightExtension](PLaplaceComparison/HeightExtension.lean) |
| What is the weak equation for the Green potential? | Proposition 5.1 | [WeakTransform](PLaplaceComparison/WeakTransform.lean), [IntrinsicGreen](PLaplaceComparison/IntrinsicGreen.lean), [GreenFlux](PLaplaceComparison/GreenFlux.lean) |
| What does equality in the tangential trace inequality imply? | Lemmas 2.1, 2.3 and 3.1 | [Bochner](PLaplaceComparison/Bochner.lean) |
| How does equality at the pole produce a regular contact? | Theorem 1.3, Lemmas 4.5–4.6 | [Segment](PLaplaceComparison/Segment.lean), [Contact](PLaplaceComparison/Contact.lean) |
| How does the signed equation force the radial derivative to be negative? | Lemmas 3.3–3.4 | [Signed](PLaplaceComparison/Signed.lean) |
| How do we construct the radial solution and follow the first zero? | Lemmas 3.3–3.4 | [InitialValue](PLaplaceComparison/InitialValue.lean), [EuclideanCrossing](PLaplaceComparison/EuclideanCrossing.lean) |
| How does rescaling at a large central height give a uniform lower bound for the speed? | Lemma 3.5 | [Shooting](PLaplaceComparison/Shooting.lean) |
| Why is the largest admissible central value attained? | Lemma 4.2, Proposition 4.10 | [MaximalProfile](PLaplaceComparison/MaximalProfile.lean) |
| Why is the radial coefficient in the integral estimate sharp? | Corollary 1.1, Lemmas 4.8–4.9 | [Phase](PLaplaceComparison/Phase.lean), [SharpRadial](PLaplaceComparison/SharpRadial.lean) |
| When is the supremum of the radial logarithmic slope a maximum? | Theorem 1.4 | [Peak](PLaplaceComparison/Peak.lean) |
| How does the radial equation identify the critical source? | Theorem 1.5, Lemma 4.11 | [Pohozaev](PLaplaceComparison/Pohozaev.lean), [RadialCritical](PLaplaceComparison/RadialCritical.lean) |
| What remains at critical growth? | Theorem 1.5 | [GlobalWeak](PLaplaceComparison/GlobalWeak.lean), [CriticalBubble](PLaplaceComparison/CriticalBubble.lean), [scope](VERIFICATION.md#where-the-critical-classification-enters-theorem-15) |
| Why is $p=2$ a threshold for the hyperbolic ball comparison? | Theorems 1.6–1.7 | [Conformal](PLaplaceComparison/Conformal.lean) |

## Reproduce the checks

Run the commands from the project directory containing `lakefile.toml`. The local snapshot can be checked independently of the public repository.

Use Git and [Elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) selects Lean **4.36.0**. The [Lake manifest](lake-manifest.json) pins Mathlib to [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and records the transitive dependencies.

The [vendored Tau Ceti sources](vendor/README.md) include the 1,001 files selected by the reference [AlmostHermitianMA-Lean project](https://github.com/YijieMiao/AlmostHermitianMA-Lean/tree/main/vendor). Eight additional files from the same commit support Hopf–Rinow and Rademacher’s theorem on manifolds. Lake resolves these sources through the local `TauCeti` package. The default build follows imports from the companion library. It does not build unrelated vendor modules.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean paper/Numbered.lean
```

On computers with limited resources, run `python scripts/verify.py --combined` after fetching the cache. [The generator](scripts/combined.py) collects the imports, orders the 136 local files by their dependencies and copies every proof body unchanged into separate sections under `.lake/combined`. Lake builds `PLaplaceCombined` (122 files) and `PLaplaceApplications` (14 files). The audit covers both targets and the statement index imports the applications. This avoids repeated library loading. The combined check leaves the sufficiency of each file’s own imports to the separate modular build.

After fetching the cache, `python scripts/verify.py` runs the three checks and verifies the Lean version, Mathlib pin, checksums of all 1,009 vendor files, PDF fingerprint and root imports. The script uses only the Python standard library. To limit the download, pass the Mathlib module names imported by the source files to `lake exe cache get`.

[Audit.lean](Audit.lean) inspects the transitive axiom dependencies of the companion theorems, definitions and opaque declarations. It rejects project axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. [Numbered.lean](paper/Numbered.lean) prints the types of selected declarations so that readers can compare their hypotheses with the paper.

### Including the geometry proofs

Start in the repository root. The geometry extension imports the combined targets, so it requires the combined build even if a modular build has already succeeded. See [geometry reproduction](DGVolume/README.md#reproduction) for the difference between running Lean and inspecting the saved reports.

```sh
lake exe cache get
python scripts/verify.py --combined
cd DGVolume
python verify_volume.py --companion ..
python check_paper.py
cd ..
python scripts/check_claims.py
```

## Manuscript and attribution

[Pages 4–5 of the paper](paper/PLaplaceComparison.pdf#page=4) compare Theorem 1.1 with the local estimates of [Sun, Wang and Zhang](https://arxiv.org/abs/2612.30576). For $1<p<n$, Remark 1.1 gives an example that satisfies our growth assumptions even though $f'(1)/f(1)>p^*-1$.

Run `python scripts/check_claims.py` to match each completion label with its formal statements in the saved reports. This is a read-only consistency check. Run the Lean builds above to regenerate the reports.

Authors with a local copy of the TeX source can run `python scripts/check_numbering.py "path/to/manuscript.tex"`. This read-only check compares the order and numbering of the statements with the guide. The reported statuses come from the guide. Mathematical equivalence still requires reviewing the Lean statements and their hypotheses.

The [41-page manuscript](paper/PLaplaceComparison.pdf) is the reference for the numbering in this repository. The [proof guide](VERIFICATION.md) describes an alternative argument for the radial critical case. The authors of the paper are credited above. OpenAI Codex assisted in writing and checking this Lean companion. The manuscript contains its own disclosure.
