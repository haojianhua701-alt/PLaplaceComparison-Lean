# Snapshot 05 · Volume bounds and weak tests on manifolds

This snapshot adds a saved build of the volume comparison library and the signature of `localBishopGromov_absolute_upper`. New proofs treat smooth test functions, their extension to locally Lipschitz tests, ball estimates, Euclidean examples and the spectral bound. The guide also records progress on the necessity direction of Theorem 1.2.

## Scope in the archived proof guide

The final column of `VERIFICATION.md` marked **11 of 41** numbered statements `Complete`. The preceding count was 7. The count follows the wording of the guide at the time.

The new labels were `Lemma 2.5`, `Lemma 2.6`, `Proposition 3.6`, `Proposition 4.1`.

There is a qualification to the historical count. In `DGVolume/CheckDensity.txt`, `lemma_2_6_smooth` assumes `0 < f (u x)` throughout the open ball. Its radial minorant may already vanish. The proof allowing the source itself to vanish appears in [snapshot 07](07-regularity.md).

## Recorded checks

`paper/checked-statements.txt` lists 136 source modules and 618 public theorem or lemma declarations. The two combined targets passed in the saved report, which is unchanged from [snapshot 03](03-geometry.md). It reports `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

`DGVolume/geometry-build.txt` records a successful build. `DGVolume/checked-volume.txt` prints the volume bound with the same three axiom dependencies.

`DGVolume/paper-modules.sha256` covers 57 Lean files, including the audit sources. The archive contains 5 module audit reports. The table lists the reports added in this snapshot.

| New report in `DGVolume/` | Modules in the passing audit |
|---|---:|
| `CheckBall.txt` | 13 |
| `CheckBochner.txt` | 13 |
| `CheckDensity.txt` | 7 |
| `CheckEstimates.txt` | 8 |
| `CheckObstruction.txt` | 11 |

The results above come from archived logs. Lean was not rerun for this history. Declaration counts include intermediate results and do not establish equivalence with a manuscript statement.

## File changes

Compared with [Snapshot 04](04-dgvolume.md), the archive contains 2,239 files. Counts compare uncompressed bytes at matching paths. Directory entries and ZIP metadata are excluded.

| Area | Added | Modified | Removed |
|---|---:|---:|---:|
| Other companion files | 0 | 3 | 0 |
| Local geometry sources and Lean checks | 56 | 0 | 0 |
| Other geometry files | 10 | 2 | 0 |
| **Total** | **66** | **5** | **0** |

The guide revised entries for `Theorem 1.2`, `Lemma 2.1`, `Lemma 2.5`, `Lemma 2.6`, `Proposition 3.6`, `Proposition 3.8`, `Lemma 3.9`, `Proposition 4.1`, `Lemma 4.5`.

<details>
<summary>Changed paths and module names</summary>

**Added**

- Lean modules in `DGVolume/`

  `AdaptedBasis`, `AdaptedValue`, `AnnulusComparison`, `AnnulusRay`, `AnnulusTest`, `BallComparison`, `ChartInner`, `ChartLimit`, `ChartMetric`, `ChartPatch`, `ChartScalar`, `CheckBall`,
  `CheckBochner`, `CheckDensity`, `CheckEstimates`, `CheckObstruction`, `ContactBall`, `CoordinateRicci`, `Criterion`, `CriterionSource`, `CriterionTests`, `CriticalProfile`, `EuclideanObstruction`, `EuclideanRegular`,
  `ExcessTest`, `ExponentialPair`, `ExtendTests`, `InverseMetric`, `LocalizeTests`, `ManifoldObstruction`, `MetricJet`, `MetricPullback`, `MetricVolume`, `Mollify`, `NormalCoordinates`, `NormalMap`,
  `PolarExcess`, `PolarIntegral`, `PolarRatio`, `RadialWeak`, `RayComparison`, `RiemannianBochner`, `RiemannianFrame`, `Selection`, `SelectionLimit`, `SelectionSource`, `SelectionWeak`, `SmoothResults`,
  `SmoothWeak`, `SpectralRicci`, `StrictBall`, `StrictBarrier`, `VolumeAbsolute`, `VolumeSpectral`, `WeakRay`, `WeightedObstruction`.

- `DGVolume/CheckBall.txt`, `DGVolume/CheckBochner.txt`, `DGVolume/CheckDensity.txt`, `DGVolume/CheckEstimates.txt`, `DGVolume/CheckObstruction.txt`, `DGVolume/check_paper.py`, `DGVolume/checked-volume.txt`, `DGVolume/geometry-build.txt`, `DGVolume/paper-modules.sha256`, `DGVolume/verify_volume.py`.

**Modified**

- `README.md`, `VERIFICATION.md`, `scripts/check_numbering.py`.

- `DGVolume/README.md`, `DGVolume/check_transfer.py`.

</details>

## Archive identity

This entry documents a local ZIP archive. The seven snapshots are ordered by file time, starting from Git commit `a684d80` as the baseline. The time is the file’s last modification time, rounded down to whole seconds.

| Item | Value |
|---|---|
| Archive | `PLaplace-Lean-4.36.0-partial-11-of-41.zip` |
| Saved in UTC | `2026-12-19T15:56:27Z` |
| ZIP bytes | 8,746,198 |
| SHA-256 of ZIP | `164b88f6c5456e1b08896844391ae92462ebb6954c4c51638a63538db5cedcff` |
| Lean | `4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Comparison base | [Snapshot 04](04-dgvolume.md) |
| Guide SHA-256 | `d72ae8eae1461ecce8e51dcdadb091028b72e9d8e964bfd96a703b3e327f0403` |
| Companion audit SHA-256 | `eabf04f4d6d33ef497085c2ecef89f994cca3eaa6d0d342a1d41d0dc5e4172c6` |
| Geometry proof inventory SHA-256 | `d1333320f092c27b967570b210ba30a566ddd6d7074942afec6df623413dfe5f` |
| Manuscript PDF SHA-256 | `2ac77cd4f8cb80fad319a05bf12975344dd4d3b711a5664fa0c4b0aa12eafa6d` |

Paths in the file lists omit the archive prefix `PLaplaceComparison-Lean/`. All SHA-256 values use original bytes. The PDF is unchanged from the baseline commit.

The file digests in the SHA-256 manifests shipped with this archive were checked against the ZIP contents when preparing this history.

[Next snapshot](06-radial.md)
