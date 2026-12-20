# Snapshot 02 · Lean 4.36 and the critical equation

The archive pins Lean 4.36.0 and includes 1,001 Tau Ceti sources. The build script groups the companion modules in dependency order. The three new modules are `CriticalScaling.lean`, `CriticalBubble.lean` and `Dirichlet.lean`.

## Scope in the archived proof guide

The final column of `VERIFICATION.md` marked **7 of 41** numbered statements `Complete`. The preceding count was 7. The count follows the wording of the guide at the time.

No completion labels changed.

The first two files add the scaling of the weak equation and a radial gradient identity for Theorem 1.5. The Dirichlet argument for Lemma 2.2 works in a Hilbert space. The geometric construction on a manifold ball and the estimate at its center remained open.

## Recorded checks

`paper/checked-statements.txt` lists 122 source modules and 514 public theorem or lemma declarations. The combined audit passed for `PLaplaceCombined`. It reports `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

The results above come from archived logs. Lean was not rerun for this history. Declaration counts include intermediate results and do not establish equivalence with a manuscript statement.

## File changes

Compared with [Snapshot 01](01-local.md), the archive contains 1,141 files. Counts compare uncompressed bytes at matching paths. Directory entries and ZIP metadata are excluded.

| Area | Added | Modified | Removed |
|---|---:|---:|---:|
| Companion proof modules | 3 | 119 | 0 |
| Tau Ceti files and metadata | 1,004 | 0 | 0 |
| Other companion files | 1 | 11 | 0 |
| **Total** | **1,008** | **130** | **0** |

The guide revised entries for `Theorem 1.5`, `Lemma 2.2`.

<details>
<summary>Changed paths and module names</summary>

**Added**

- Lean modules in `PLaplaceComparison/`

  `CriticalBubble`, `CriticalScaling`, `Dirichlet`.

- 1,001 upstream Lean sources listed in `vendor/files.sha256`.

- `vendor/LICENSE`, `vendor/README.md`, `vendor/files.sha256`.

- `scripts/combined.py`.

**Modified**

- Lean modules in `PLaplaceComparison/`

  `Bochner`, `Branch`, `CompactBranch`, `CompactSource`, `Conformal`, `Contact`, `ContactBand`, `ContactError`, `ContactPoint`, `CorrectionPrimitive`, `Critical`, `CriticalPohozaev`,
  `CriticalPrimitive`, `CriticalSlope`, `Crossing`, `Delay`, `Dependence`, `Endpoint`, `EndpointBarrier`, `Energy`, `Euclidean`, `EuclideanCrossing`, `ExpObstacle`, `ExpPullback`,
  `Extremal`, `FieldCalculus`, `FieldChain`, `FirstZero`, `FixedRadius`, `Flux`, `FluxDivergence`, `HeightCases`, `Hyperbolic`, `Inheritance`, `InitialValue`, `IntegralLimit`,
  `InverseAlgebra`, `InverseComparison`, `InverseDrift`, `InverseLimit`, `JetComposition`, `JetDivergence`, `JetOperator`, `LargeInitial`, `LimitProfile`, `Linearization`, `LogCorrection`, `Manuscript`,
  `MaxHeight`, `MaximalProfile`, `MaximalSlope`, `MaximumJet`, `MetricCompatibility`, `MovingSpeed`, `Nearby`, `NormalBochner`, `NormalChart`, `NormalCurves`, `NormalData`, `NormalDifferential`,
  `NormalFlux`, `NormalFrame`, `NormalGradient`, `NormalIdentities`, `NormalInverse`, `NormalLaplacian`, `NormalOperator`, `NormalProduct`, `NormalRicci`, `NormalTrace`, `Normalize`, `NormalizedControl`,
  `OrdinaryDivergence`, `Peak`, `Phase`, `Picone`, `PiconeEnergy`, `PiconeTest`, `PiconeYoung`, `Pohozaev`, `PositiveSource`, `Problem`, `ProfileBounds`, `ProfileConvergence`,
  `ProfilePullback`, `Proposition410`, `Radial`, `RadialBounds`, `RadialCritical`, `RadialObstruction`, `RadialRate`, `RegularPoint`, `Rescale`, `Riccati`, `Scale`, `ScaleLimits`,
  `SharpRadial`, `Shooting`, `ShootingLimit`, `Signed`, `SlopeBarrier`, `SlopeEquation`, `SourceFamily`, `SourceLimit`, `SpectralEndpoint`, `SphereEndpoint`, `Stability`, `Subcritical`,
  `TailBound`, `TangentialBound`, `TrialOperator`, `TrialSpeed`, `Uniqueness`, `Volterra`, `VolumeDerivative`, `WeakChart`, `WeakDivergence`, `WeakIdentities`, `Weights`.

- `.gitattributes`, `Audit.lean`, `PLaplaceComparison.lean`, `README.md`, `VERIFICATION.md`, `lake-manifest.json`, `lakefile.toml`, `lean-toolchain`, `paper/Numbered.lean`, `paper/checked-statements.txt`, `scripts/verify.py`.

</details>

## Archive identity

This entry documents a local ZIP archive. The seven snapshots are ordered by file time, starting from Git commit `a684d80` as the baseline. The time is the file’s last modification time, rounded down to whole seconds.

| Item | Value |
|---|---|
| Archive | `PLaplaceComparison-Lean-4.36.0.zip` |
| Saved in UTC | `2026-12-19T06:53:48Z` |
| ZIP bytes | 5,026,898 |
| SHA-256 of ZIP | `dc23c665b191ef1a4d12e0bf0fc913d93cd0b5670285bedb1fff6d866defdab8` |
| Lean | `4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Comparison base | [Snapshot 01](01-local.md) |
| Guide SHA-256 | `35ada3cd599f01f7bc9c92cea9f6c3310e39887a0745a93d314e0ab699b8ebdb` |
| Companion audit SHA-256 | `bb3337e29100b0c14a10822e026159e853a4f07cb828af2cf8ed92bf3627bfcb` |
| Manuscript PDF SHA-256 | `2ac77cd4f8cb80fad319a05bf12975344dd4d3b711a5664fa0c4b0aa12eafa6d` |

Paths in the file lists omit the archive prefix `PLaplaceComparison-Lean/`. All SHA-256 values use original bytes. The PDF is unchanged from the baseline commit.

The file digests in the SHA-256 manifests shipped with this archive were checked against the ZIP contents when preparing this history.

[Next snapshot](03-geometry.md)
