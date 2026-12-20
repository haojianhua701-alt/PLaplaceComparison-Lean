# Snapshot 06 · Radial speeds and first variation

The new files compare radial speeds as the curvature parameter varies. They also treat first variation at the pole, the shooting interval, admissible slopes and large-height estimates. `scripts/check_claims.py` links completion labels to signatures and axiom reports.

## Scope in the archived proof guide

The final column of `VERIFICATION.md` marked **13 of 41** numbered statements `Complete`. The preceding count was 11. The count follows the wording of the guide at the time.

The new labels were `Corollary 4.2`, `Lemma 5.2`.

Corollary 4.2 and Lemma 5.2 account for the two additional labels. The radial case of Theorem 1.3 still left comparison for arbitrary weak solutions, propagation of contact and global isometry open. The strict source hypothesis for Lemma 2.6 persisted from [snapshot 05](05-manifold.md).

## Recorded checks

`paper/checked-statements.txt` lists 136 source modules and 618 public theorem or lemma declarations. The two combined targets passed in the saved report, which is unchanged from [snapshot 03](03-geometry.md). It reports `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

The geometry build and volume bound reports are unchanged from [snapshot 05](05-manifold.md).

`DGVolume/paper-modules.sha256` covers 121 Lean files, including the audit sources. The archive contains 9 module audit reports. The table lists the reports added in this snapshot.

| New report in `DGVolume/` | Modules in the passing audit |
|---|---:|
| `CheckCurvature.txt` | 17 |
| `CheckEnvelope.txt` | 9 |
| `CheckHeights.txt` | 11 |
| `CheckSlopes.txt` | 23 |

The results above come from archived logs. Lean was not rerun for this history. Declaration counts include intermediate results and do not establish equivalence with a manuscript statement.

## File changes

Compared with [Snapshot 05](05-manifold.md), the archive contains 2,308 files. Counts compare uncompressed bytes at matching paths. Directory entries and ZIP metadata are excluded.

| Area | Added | Modified | Removed |
|---|---:|---:|---:|
| Other companion files | 1 | 2 | 0 |
| Local geometry sources and Lean checks | 64 | 0 | 0 |
| Other geometry files | 4 | 3 | 0 |
| **Total** | **69** | **5** | **0** |

The guide revised entries for `Theorem 1.3`, `Corollary 1.1`, `Theorem 1.7`, `Proposition 3.11`, `Proposition 4.3`, `Corollary 4.2`, `Proposition 4.10`, `Lemma 5.2`.

<details>
<summary>Changed paths and module names</summary>

**Added**

- `scripts/check_claims.py`.

- Lean modules in `DGVolume/`

  `AllSlopes`, `BallSpheres`, `BoundaryComparison`, `BranchEnergy`, `CheckCurvature`, `CheckEnvelope`, `CheckHeights`, `CheckSlopes`, `CompareProfiles`, `ConstantBarrier`, `CriticalEscape`, `CriticalFast`,
  `CriticalLocal`, `Elasticity`, `EnergyBounds`, `EntireSpeed`, `EqualPole`, `ExtendParameter`, `GapContact`, `GapPositive`, `GlobalSuper`, `GreenShape`, `GreenTail`, `HeightDerivative`,
  `HeightInterval`, `HeightSpeed`, `InteriorToZero`, `LimitProfiles`, `LocalRadius`, `MatchedRadius`, `PhaseContact`, `PoleBounds`, `PoleCompact`, `PoleLinear`, `PoleVariation`, `PowerRescale`,
  `PowerTail`, `RadialConstants`, `RadialContact`, `RadialEnvelope`, `RadialExtrema`, `RadialOrder`, `RadialSharp`, `RangedCritical`, `RangedEscape`, `RangedFast`, `RangedProfiles`, `RangedRadius`,
  `RangedSuper`, `ShootingGap`, `SlopeCompletion`, `SlopeRange`, `SpeedDecay`, `StrictCurvature`, `SuperAnnulus`, `SuperBall`, `SuperFast`, `SuperFloor`, `TerminalBounds`, `TerminalVariation`,
  `WronskianBridge`, `WronskianModel`, `WronskianSign`, `WronskianXi`.

- `DGVolume/CheckCurvature.txt`, `DGVolume/CheckEnvelope.txt`, `DGVolume/CheckHeights.txt`, `DGVolume/CheckSlopes.txt`.

**Modified**

- `README.md`, `VERIFICATION.md`.

- `DGVolume/README.md`, `DGVolume/check_paper.py`, `DGVolume/paper-modules.sha256`.

</details>

## Archive identity

This entry documents a local ZIP archive. The seven snapshots are ordered by file time, starting from Git commit `a684d80` as the baseline. The time is the file’s last modification time, rounded down to whole seconds.

| Item | Value |
|---|---|
| Archive | `PLaplace-Lean-4.36.0-partial-13-of-41.zip` |
| Saved in UTC | `2026-12-19T17:04:15Z` |
| ZIP bytes | 8,897,730 |
| SHA-256 of ZIP | `dc57ee9ba12760c443cc06f55280a346b07f5939e168983fde19a19ac4a3bb54` |
| Lean | `4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Comparison base | [Snapshot 05](05-manifold.md) |
| Guide SHA-256 | `a35d7332ec36353703490e2124801c511941485eea9c389e20182343a16c7314` |
| Companion audit SHA-256 | `eabf04f4d6d33ef497085c2ecef89f994cca3eaa6d0d342a1d41d0dc5e4172c6` |
| Geometry proof inventory SHA-256 | `396cb75d34a4a9fbba2fb58ad145b92bd25341191e79c637ad2b552efcf8aaf3` |
| Manuscript PDF SHA-256 | `2ac77cd4f8cb80fad319a05bf12975344dd4d3b711a5664fa0c4b0aa12eafa6d` |

Paths in the file lists omit the archive prefix `PLaplaceComparison-Lean/`. All SHA-256 values use original bytes. The PDF is unchanged from the baseline commit.

The file digests in the SHA-256 manifests shipped with this archive were checked against the ZIP contents when preparing this history.

[Next snapshot](07-regularity.md)
