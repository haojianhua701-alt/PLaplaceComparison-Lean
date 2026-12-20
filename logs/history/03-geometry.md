# Snapshot 03 · Riemannian weak formulations

Fourteen application modules add intrinsic weak equations, tests for spectral estimates, polar volume calculations and a transformed weak identity. Eight more Tau Ceti sources enter the geometry selection. The saved build splits the companion into `PLaplaceCombined` and `PLaplaceApplications`.

## Scope in the archived proof guide

The final column of `VERIFICATION.md` marked **7 of 41** numbered statements `Complete`. The preceding count was 7. The count follows the wording of the guide at the time.

No completion labels changed.

The proof of the Picone inequality in Lemma 2.5 used compactly supported locally Lipschitz tests. The spectral argument in Proposition 4.1 still required polar volume data. Neither statement received a completion label at this stage.

## Recorded checks

`paper/checked-statements.txt` lists 136 source modules and 618 public theorem or lemma declarations. The combined audit passed for `PLaplaceCombined` and `PLaplaceApplications`. It reports `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

The results above come from archived logs. Lean was not rerun for this history. Declaration counts include intermediate results and do not establish equivalence with a manuscript statement.

## File changes

Compared with [Snapshot 02](02-lean-4.36.md), the archive contains 1,165 files. Counts compare uncompressed bytes at matching paths. Directory entries and ZIP metadata are excluded.

| Area | Added | Modified | Removed |
|---|---:|---:|---:|
| Companion proof modules | 14 | 0 | 0 |
| Tau Ceti files and metadata | 10 | 1 | 0 |
| Other companion files | 0 | 11 | 0 |
| **Total** | **24** | **12** | **0** |

The guide revised entries for `Theorem 1.5`, `Lemma 2.5`, `Lemma 2.6`, `Proposition 4.1`, `Proposition 4.4`, `Lemma 4.5`, `Corollary 4.1`, `Proposition 5.1`.

<details>
<summary>Changed paths and module names</summary>

**Added**

- Lean modules in `PLaplaceComparison/`

  `GlobalWeak`, `GradientBound`, `GradientEnergy`, `GreenFlux`, `HeightExtension`, `Intrinsic`, `IntrinsicGreen`, `ManifoldSpectrum`, `MeasurableApprox`, `PolarComparison`, `PolarVolume`, `Segment`,
  `SpectralTest`, `WeakTransform`.

- 8 upstream Lean sources listed in `vendor/geometry.sha256`.

- `vendor/geometry.sha256`, `vendor/lakefile.toml`.

**Modified**

- `vendor/README.md`.

- `.gitignore`, `Audit.lean`, `PLaplaceComparison.lean`, `README.md`, `VERIFICATION.md`, `lake-manifest.json`, `lakefile.toml`, `paper/Numbered.lean`, `paper/checked-statements.txt`, `scripts/combined.py`, `scripts/verify.py`.

</details>

## Archive identity

This entry documents a local ZIP archive. The seven snapshots are ordered by file time, starting from Git commit `a684d80` as the baseline. The time is the file’s last modification time, rounded down to whole seconds.

| Item | Value |
|---|---|
| Archive | `PLaplaceComparison-Lean-4.36.0-geometry.zip` |
| Saved in UTC | `2026-12-19T07:59:31Z` |
| ZIP bytes | 5,126,947 |
| SHA-256 of ZIP | `0b57f069c1621a5fec2ea674ab256b9063a330e1cafc59a9c2dd5cd70b5090d9` |
| Lean | `4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Comparison base | [Snapshot 02](02-lean-4.36.md) |
| Guide SHA-256 | `e230726d11c69dfc16e43c543d868f6cbd6e570516826cf895f835c1348d0685` |
| Companion audit SHA-256 | `eabf04f4d6d33ef497085c2ecef89f994cca3eaa6d0d342a1d41d0dc5e4172c6` |
| Manuscript PDF SHA-256 | `2ac77cd4f8cb80fad319a05bf12975344dd4d3b711a5664fa0c4b0aa12eafa6d` |

Paths in the file lists omit the archive prefix `PLaplaceComparison-Lean/`. All SHA-256 values use original bytes. The PDF is unchanged from the baseline commit.

The file digests in the SHA-256 manifests shipped with this archive were checked against the ZIP contents when preparing this history.

[Next snapshot](04-dgvolume.md)
