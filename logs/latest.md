# Verification record · 2026-12-23

The [proof guide](../VERIFICATION.md) identifies the 14 completed manuscript statements and the remaining inputs for the other 27. A count of modules or declarations cannot be used as a count of completed statements.

## Scope of this update

The [revised abstract](../paper/PLaplaceComparison.pdf#page=1) states the rigidity conclusion, the threshold for attaining the sharp logarithmic gradient bound and the conformal comparison along regular level sets. The [proof guide](../VERIFICATION.md) now gives the revised starting pages for Theorems 1.1, 1.5 and 1.7 and Propositions 3.8 and 4.7. The manuscript still has 41 numbered results. Only the PDF checksum changed in the table below.

The Lean sources and saved audit outputs are unchanged from [dc97b33](https://github.com/haojianhua701-alt/PLaplaceComparison-Lean/commit/dc97b334f93dee28e94658bf4456939a866999f4). The numbering and claim checks were repeated for this update. No new Lean build was run.

## Inputs

* Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
* 136 companion modules in two compilation units with 122 and 14 bodies. The regenerated sources match the SHA-256 values in the [Lean output](../paper/checked-statements.txt).
* The [Tau Ceti inventory](../vendor/README.md) covers 1,009 files. Only modules reached by imports are needed for this build.
* The [upstream build](../DGVolume/geometry-build.txt) and [volume theorem](../DGVolume/checked-volume.txt) cover the 992-module Bishop–Gromov dependency tree. The [volume transfer log](../DGVolume/checked-transfer.txt) records the earlier transfer check. The later [Ricci audit](../DGVolume/CheckObstruction.txt) supplies the geometric estimate used there.
* The 186 geometric analysis modules were compiled separately. Their audits use full imports, including private declarations.

## Local geometric analysis reports

Each row links to the output of a Lean audit. The last column counts the statements individually printed with their axiom dependencies. The module-level audit also examines declarations that are absent from these printed lists. Accepted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

| Report | Modules | Printed axiom lists |
| --- | ---: | ---: |
| [CheckObstruction](../DGVolume/CheckObstruction.txt) | 11 | 5 |
| [CheckBall](../DGVolume/CheckBall.txt) | 13 | 9 |
| [CheckEstimates](../DGVolume/CheckEstimates.txt) | 8 | 6 |
| [CheckDensity](../DGVolume/CheckDensity.txt) | 7 | 9 |
| [CheckBochner](../DGVolume/CheckBochner.txt) | 13 | 6 |
| [CheckCurvature](../DGVolume/CheckCurvature.txt) | 17 | 2 |
| [CheckHeights](../DGVolume/CheckHeights.txt) | 11 | 2 |
| [CheckEnvelope](../DGVolume/CheckEnvelope.txt) | 9 | 4 |
| [CheckSlopes](../DGVolume/CheckSlopes.txt) | 23 | 5 |
| [CheckLocal](../DGVolume/CheckLocal.txt) | 21 | 30 |
| [CheckContinuation](../DGVolume/CheckContinuation.txt) | 16 | 47 |
| [CheckRigidity](../DGVolume/CheckRigidity.txt) | 16 | 40 |
| [CheckSource](../DGVolume/CheckSource.txt) | 21 | 61 |

## Numbering and checksums

The read-only numbering check matched 7 theorems, 3 corollaries, 19 lemmas and 12 propositions against the authors’ TeX file. The [claim checker](../scripts/check_claims.py) compares completion labels with formal declarations and saved dependencies. This textual check cannot decide equivalence with a mathematical statement.

| File | SHA-256 |
| --- | --- |
| [paper/PLaplaceComparison.pdf](../paper/PLaplaceComparison.pdf) | `65065dbdced622f52d1e1a0f426d13f06d428b5fc2bcbd1834a58f27334c93f3` |
| [paper/checked-statements.txt](../paper/checked-statements.txt) | `eabf04f4d6d33ef497085c2ecef89f994cca3eaa6d0d342a1d41d0dc5e4172c6` |
| [DGVolume/files.sha256](../DGVolume/files.sha256) | `bd20bca291c8ea76d7a465108954961db9318454115aa8e80e5fc7ac4b7594dc` |
| [DGVolume/paper-modules.sha256](../DGVolume/paper-modules.sha256) | `ce37d7c8eb393691098c02906da20dd45de38392533266b3144bbd8e8db82a5f` |
| [vendor/files.sha256](../vendor/files.sha256) | `1b2e3c95f14303136a6cad5828d2ec61baca7ee1cbf6fb6c91e82a801a6f0d6d` |
| [vendor/geometry.sha256](../vendor/geometry.sha256) | `624aec04b9fc0c366d0acd276342d51385d2f06fa33e21250e036eeb5e90abd3` |
| [DGVolume/CheckObstruction.txt](../DGVolume/CheckObstruction.txt) | `68e1968a15df56d8d97e21d4676dbe0a11734c19b22e54bee0a36a42b0ca374d` |
| [DGVolume/CheckBall.txt](../DGVolume/CheckBall.txt) | `b6da454103fae10a5b2cf1d9d612e64a08b807e5d05f0f4442bf25e6a9dae1bc` |
| [DGVolume/CheckEstimates.txt](../DGVolume/CheckEstimates.txt) | `01c15318a9bc893d5131765fd044456cbe9c8ed1bff0cc8f084b3bcb7c19b278` |
| [DGVolume/CheckDensity.txt](../DGVolume/CheckDensity.txt) | `5c47c5da97d028b939817573b3d5670313dadd9d4a585eb4b1000f137b8faef6` |
| [DGVolume/CheckBochner.txt](../DGVolume/CheckBochner.txt) | `4490d52a8096c36cb075f1e1d06f88f996a09bfb8ebfc8be973bef050f63952c` |
| [DGVolume/CheckCurvature.txt](../DGVolume/CheckCurvature.txt) | `d21adec2181947f902a9d4f1cf8b07e01ba38330a9b8751568c0cc3ffce0ec05` |
| [DGVolume/CheckHeights.txt](../DGVolume/CheckHeights.txt) | `7ca388dedd2de57be91495b220ccd4867fbb918113b5748426c40a1891cd7446` |
| [DGVolume/CheckEnvelope.txt](../DGVolume/CheckEnvelope.txt) | `78e95cc10a6537134fe1f0a2dfe82400a3d8b6b6d80ceee5a8e3f0e36a99a6c9` |
| [DGVolume/CheckSlopes.txt](../DGVolume/CheckSlopes.txt) | `623c73f1f21d3869a889b3a03c7893e28b1c5bd1a440e7fc83b6f44b761977b1` |
| [DGVolume/CheckLocal.txt](../DGVolume/CheckLocal.txt) | `0bbef4808c398c3eb57a8f8f67c6fde3749cacf44bb1bbea725107312c01c4e7` |
| [DGVolume/CheckContinuation.txt](../DGVolume/CheckContinuation.txt) | `728168ec6a9db8e39ab6d0dee25adba5e48113910c9ce03ea3e9ada0d433c9b5` |
| [DGVolume/CheckRigidity.txt](../DGVolume/CheckRigidity.txt) | `c435c9abd0a02d960673390ebb0f82c63a6667fbd688b73d838ec215fd0211ca` |
| [DGVolume/CheckSource.txt](../DGVolume/CheckSource.txt) | `2929a30b3d2311cab8766640eb633e9068c06f3fbd9cfeb7ddcb484d080b5bab` |

See the [reproduction steps](../README.md#including-the-geometry-proofs) to rerun the checks.
