# Snapshot 01 · Radial equations and local identities

The companion grew from seven to 119 source modules. The new files cover radial shooting, continuation, inverse profiles and limiting arguments. Separate groups develop Picone inequalities, coordinate calculations at regular points and weak formulations.

## Scope in the archived proof guide

The final column of `VERIFICATION.md` marked **7 of 41** numbered statements `Complete`. The preceding count was 0. The count follows the wording of the guide at the time.

The new labels were `Lemma 3.3`, `Lemma 3.4`, `Lemma 3.5`, `Lemma 4.2`, `Lemma 4.8`, `Lemma 4.9`, `Lemma 4.11`.

The seven labels refer to radial equations with their stated data. For instance, Lemma 4.8 treats a specified radial profile. Constructing that profile at the maximal height was still a separate step. The global gradient comparison for general weak solutions remained open.

## Recorded checks

`paper/checked-statements.txt` lists 119 source modules and 496 public theorem or lemma declarations. The modular audit passed for all 119 modules. It reports `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

The results above come from archived logs. Lean was not rerun for this history. Declaration counts include intermediate results and do not establish equivalence with a manuscript statement.

## File changes

Compared with Git commit `a684d80a54d412fc0181548a2b56754d7443c377`, the archive contains 133 files. Counts compare uncompressed bytes at matching paths. Directory entries and ZIP metadata are excluded.

| Area | Added | Modified | Removed |
|---|---:|---:|---:|
| Companion proof modules | 112 | 0 | 0 |
| Other companion files | 1 | 8 | 0 |
| **Total** | **113** | **8** | **0** |

Only line endings changed in `lakefile.toml` and `lean-toolchain`.

The guide revised entries for `Theorem 1.2`, `Theorem 1.3`, `Corollary 1.1`, `Theorem 1.5`, `Theorem 1.7`, `Lemma 2.1`, `Lemma 2.3`, `Lemma 2.5`, `Lemma 3.1`, `Lemma 3.2`, `Lemma 3.3`, `Lemma 3.4`, `Lemma 3.5`, `Proposition 3.6`, `Proposition 3.11`, `Lemma 4.2`, `Lemma 4.8`, `Lemma 4.9`, `Proposition 4.10`, `Lemma 4.11`.

<details>
<summary>Changed paths and module names</summary>

**Added**

- Lean modules in `PLaplaceComparison/`

  `Branch`, `CompactBranch`, `CompactSource`, `ContactBand`, `ContactError`, `ContactPoint`, `CorrectionPrimitive`, `CriticalPohozaev`, `CriticalPrimitive`, `CriticalSlope`, `Crossing`, `Delay`,
  `Dependence`, `Endpoint`, `EndpointBarrier`, `Energy`, `Euclidean`, `EuclideanCrossing`, `ExpObstacle`, `ExpPullback`, `Extremal`, `FieldCalculus`, `FieldChain`, `FirstZero`,
  `FixedRadius`, `FluxDivergence`, `HeightCases`, `Hyperbolic`, `Inheritance`, `InitialValue`, `IntegralLimit`, `InverseAlgebra`, `InverseComparison`, `InverseDrift`, `InverseLimit`, `JetComposition`,
  `JetDivergence`, `JetOperator`, `LargeInitial`, `LimitProfile`, `Linearization`, `LogCorrection`, `Manuscript`, `MaxHeight`, `MaximalProfile`, `MaximalSlope`, `MaximumJet`, `MetricCompatibility`,
  `MovingSpeed`, `Nearby`, `NormalBochner`, `NormalChart`, `NormalCurves`, `NormalData`, `NormalDifferential`, `NormalFlux`, `NormalFrame`, `NormalGradient`, `NormalIdentities`, `NormalInverse`,
  `NormalLaplacian`, `NormalOperator`, `NormalProduct`, `NormalRicci`, `NormalTrace`, `Normalize`, `NormalizedControl`, `OrdinaryDivergence`, `Phase`, `Picone`, `PiconeEnergy`, `PiconeTest`,
  `PiconeYoung`, `Pohozaev`, `PositiveSource`, `Problem`, `ProfileBounds`, `ProfileConvergence`, `ProfilePullback`, `Proposition410`, `Radial`, `RadialBounds`, `RadialCritical`, `RadialObstruction`,
  `RadialRate`, `RegularPoint`, `Rescale`, `Riccati`, `ScaleLimits`, `SharpRadial`, `Shooting`, `ShootingLimit`, `Signed`, `SlopeBarrier`, `SlopeEquation`, `SourceFamily`,
  `SourceLimit`, `SpectralEndpoint`, `SphereEndpoint`, `Stability`, `Subcritical`, `TailBound`, `TangentialBound`, `TrialOperator`, `TrialSpeed`, `Uniqueness`, `Volterra`, `VolumeDerivative`,
  `WeakChart`, `WeakDivergence`, `WeakIdentities`, `Weights`.

- `scripts/check_numbering.py`.

**Modified**

- `Audit.lean`, `PLaplaceComparison.lean`, `README.md`, `VERIFICATION.md`, `lakefile.toml`, `lean-toolchain`, `paper/Numbered.lean`, `paper/checked-statements.txt`.

</details>

## Archive identity

This entry documents a local ZIP archive. The seven snapshots are ordered by file time, starting from Git commit `a684d80` as the baseline. The time is the file’s last modification time, rounded down to whole seconds.

| Item | Value |
|---|---|
| Archive | `PLaplaceComparison-Lean-local.zip` |
| Saved in UTC | `2026-12-18T03:17:04Z` |
| ZIP bytes | 627,399 |
| SHA-256 of ZIP | `2bff771b793bcdbeaccd79fe5532498b5e095327af60e559d7a11b2afe77b371` |
| Lean | `4.19.0` |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| Comparison base | Git commit `a684d80a54d412fc0181548a2b56754d7443c377` |
| Guide SHA-256 | `df784ca81e7d6f0f2737ecf5c58a3ba462bbad5a1c7cff6293d433350fcec53e` |
| Companion audit SHA-256 | `e28af14c69286e8e2034d91cf858dad5e885ca9f04d0a64dd8620dae63e1efa7` |
| Manuscript PDF SHA-256 | `2ac77cd4f8cb80fad319a05bf12975344dd4d3b711a5664fa0c4b0aa12eafa6d` |

Paths in the file lists omit the archive prefix `PLaplaceComparison-Lean/`. All SHA-256 values use original bytes. The PDF is unchanged from the baseline commit.

[Next snapshot](02-lean-4.36.md)
