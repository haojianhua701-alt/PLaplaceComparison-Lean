# Snapshot 04 · Model volume and the transfer argument

This is the first archive with a second Lake package. `DGVolume/` contains 992 upstream Lean files for the Bishop–Gromov theorem, a model transfer proof, checks and supporting files. The entire `PLaplaceComparison-Lean/` directory is byte-for-byte unchanged.

## Scope in the archived proof guide

The final column of `VERIFICATION.md` marked **7 of 41** numbered statements `Complete`. The preceding count was 7. The count follows the wording of the guide at the time.

No completion labels changed.

The transfer argument identifies the model radius and volume used by the two packages. It takes the open-ball volume estimate as an input. This archive contains the upstream source for that estimate, but the saved transfer run only compiled the definitions needed for the transfer and `ModelTransfer.lean`.

## Recorded checks

`paper/checked-statements.txt` lists 136 source modules and 618 public theorem or lemma declarations. The two combined targets passed in the saved report, which is unchanged from [snapshot 03](03-geometry.md). It reports `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

`DGVolume/checked-transfer.txt` records five successful transfer checks. No full geometry build report is present in this archive.

The results above come from archived logs. Lean was not rerun for this history. Declaration counts include intermediate results and do not establish equivalence with a manuscript statement.

## File changes

Compared with [Snapshot 03](03-geometry.md), the archive contains 2,173 files. Counts compare uncompressed bytes at matching paths. Directory entries and ZIP metadata are excluded.

| Area | Added | Modified | Removed |
|---|---:|---:|---:|
| Upstream geometry sources | 992 | 0 | 0 |
| Local geometry sources and Lean checks | 3 | 0 | 0 |
| Other geometry files | 13 | 0 | 0 |
| **Total** | **1,008** | **0** | **0** |

<details>
<summary>Changed paths and module names</summary>

**Added**

- 992 upstream Lean sources listed in `DGVolume/files.sha256`.

- Lean modules in `DGVolume/`

  `CheckTransfer`, `CheckVolume`, `ModelTransfer`.

- `DGVolume/.gitattributes`, `DGVolume/.gitignore`, `DGVolume/CITATION.cff`, `DGVolume/LICENSE`, `DGVolume/MathlibImports.txt`, `DGVolume/NOTICE`, `DGVolume/README.md`, `DGVolume/check_transfer.py`, `DGVolume/checked-transfer.txt`, `DGVolume/files.sha256`, `DGVolume/lake-manifest.json`, `DGVolume/lakefile.toml`, `DGVolume/lean-toolchain`.

</details>

## Archive identity

This entry documents a local ZIP archive. The seven snapshots are ordered by file time, starting from Git commit `a684d80` as the baseline. The time is the file’s last modification time, rounded down to whole seconds.

| Item | Value |
|---|---|
| Archive | `PLaplace-4.36.0-with-DGVolume.zip` |
| Saved in UTC | `2026-12-19T08:06:27Z` |
| ZIP bytes | 8,599,485 |
| SHA-256 of ZIP | `b6411a4b023a03a69fadf995969d243a4eedbdc21ff1e013163c0e995a5dacde` |
| Lean | `4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Comparison base | [Snapshot 03](03-geometry.md) |
| Guide SHA-256 | `e230726d11c69dfc16e43c543d868f6cbd6e570516826cf895f835c1348d0685` |
| Companion audit SHA-256 | `eabf04f4d6d33ef497085c2ecef89f994cca3eaa6d0d342a1d41d0dc5e4172c6` |
| Manuscript PDF SHA-256 | `2ac77cd4f8cb80fad319a05bf12975344dd4d3b711a5664fa0c4b0aa12eafa6d` |

Paths in the file lists omit the archive prefix `PLaplaceComparison-Lean/`. All SHA-256 values use original bytes. The PDF is unchanged from the baseline commit.

The file digests in the SHA-256 manifests shipped with this archive were checked against the ZIP contents when preparing this history.

[Next snapshot](05-manifold.md)
