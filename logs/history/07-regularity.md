# Snapshot 07 · Regular points and conformal calculations

The archive adds local flux estimates, difference quotients, weak second derivatives in $L^2$ at regular points, a contact argument and conformal curvature formulas. `ZeroSourceBall.lean` extends Lemma 2.6 to nonnegative sources. The guide now refers to `lemma_2_6_nonneg_smooth`.

## Scope in the archived proof guide

The final column of `VERIFICATION.md` marked **13 of 41** numbered statements `Complete`. The preceding count was 13. The count follows the wording of the guide at the time.

No completion labels changed.

The additional proof for Lemma 2.6 broadens a previously counted statement. The regularity argument still had to pass from local weak derivative estimates to the smoothness needed for the Bochner calculation. The guide also leaves the global gradient comparison, rigidity and the equality cases of the conformal comparison open.

## Recorded checks

`paper/checked-statements.txt` lists 136 source modules and 618 public theorem or lemma declarations. The two combined targets passed in the saved report, which is unchanged from [snapshot 03](03-geometry.md). It reports `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

The geometry build and volume bound reports are unchanged from [snapshot 05](05-manifold.md).

`DGVolume/paper-modules.sha256` covers 143 Lean files, including the audit sources. The archive contains 10 module audit reports. The table lists the reports added in this snapshot.

| New report in `DGVolume/` | Modules in the passing audit |
|---|---:|
| `CheckLocal.txt` | 21 |

The results above come from archived logs. Lean was not rerun for this history. Declaration counts include intermediate results and do not establish equivalence with a manuscript statement.

## File changes

Compared with [Snapshot 06](06-radial.md), the archive contains 2,331 files. Counts compare uncompressed bytes at matching paths. Directory entries and ZIP metadata are excluded.

| Area | Added | Modified | Removed |
|---|---:|---:|---:|
| Other companion files | 0 | 3 | 0 |
| Local geometry sources and Lean checks | 22 | 0 | 0 |
| Other geometry files | 1 | 3 | 0 |
| **Total** | **23** | **6** | **0** |

The guide revised entries for `Theorem 1.6`, `Theorem 1.7`, `Lemma 2.1`, `Lemma 2.2`, `Lemma 2.3`, `Lemma 2.6`, `Lemma 3.2`, `Lemma 4.6`.

<details>
<summary>Changed paths and module names</summary>

**Added**

- Lean modules in `DGVolume/`

  `CheckLocal`, `ConformalComparison`, `ConformalConnection`, `ConformalCurvature`, `ConformalFactors`, `ConformalNormal`, `ConformalProfile`, `ContactMinimum`, `DropDual`, `DropEnergy`, `DropPower`, `DropSpace`,
  `DropTests`, `FirstSource`, `NormalExtension`, `RegularDifference`, `RegularFlux`, `RegularMetric`, `RegularSecant`, `RegularSecond`, `RegularWeak`, `ZeroSourceBall`.

- `DGVolume/CheckLocal.txt`.

**Modified**

- `README.md`, `VERIFICATION.md`, `scripts/check_claims.py`.

- `DGVolume/README.md`, `DGVolume/check_paper.py`, `DGVolume/paper-modules.sha256`.

</details>

## Archive identity

This entry documents a local ZIP archive. The seven snapshots are ordered by file time, starting from Git commit `a684d80` as the baseline. The time is the file’s last modification time, rounded down to whole seconds.

| Item | Value |
|---|---|
| Archive | `PLaplace-Lean-4.36.0-partial-13-of-41-regularity.zip` |
| Saved in UTC | `2026-12-20T02:25:04Z` |
| ZIP bytes | 8,979,931 |
| SHA-256 of ZIP | `c653c29ca1dabfcd2dc7192125818385412c03c6148561cdad3eedbb8cb2c8ea` |
| Lean | `4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Comparison base | [Snapshot 06](06-radial.md) |
| Guide SHA-256 | `badba30e1a13317f947af6ca3faed0acaef10f46e683a9acc6aac222b14613e1` |
| Companion audit SHA-256 | `eabf04f4d6d33ef497085c2ecef89f994cca3eaa6d0d342a1d41d0dc5e4172c6` |
| Geometry proof inventory SHA-256 | `7844789e30fd3559b8a15a055fa8425fa8b85fe713e8dd3175a1da53be7edec0` |
| Manuscript PDF SHA-256 | `2ac77cd4f8cb80fad319a05bf12975344dd4d3b711a5664fa0c4b0aa12eafa6d` |

Paths in the file lists omit the archive prefix `PLaplaceComparison-Lean/`. All SHA-256 values use original bytes. The PDF is unchanged from the baseline commit.

The file digests in the SHA-256 manifests shipped with this archive were checked against the ZIP contents when preparing this history.
