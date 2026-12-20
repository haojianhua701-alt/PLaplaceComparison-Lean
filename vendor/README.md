# Tau Ceti sources

This directory contains 1,009 unmodified Lean source files from [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0), commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, distributed under the [Apache License 2.0](LICENSE). Copyright and attribution notices are preserved in each file. The first 1,001 files follow the [vendor manifest of AlmostHermitianMA-Lean](https://github.com/YijieMiao/AlmostHermitianMA-Lean/blob/main/vendor/files.sha256). The SHA-256 of [the manifest](files.sha256) with LF line endings is `1b2e3c95f14303136a6cad5828d2ec61baca7ee1cbf6fb6c91e82a801a6f0d6d`.

The [second manifest](geometry.sha256) covers eight more files at the same revision. Its SHA-256 with LF line endings is `624aec04b9fc0c366d0acd276342d51385d2f06fa33e21250e036eeb5e90abd3`. This directory is a local Lake package with its own [configuration](lakefile.toml).

Lean is pinned to 4.36.0 and Mathlib to [`fc4f59e577`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The default build compiles the imported modules and their dependencies. The two manifests cover all Tau Ceti Lean sources distributed here, including modules outside the default build.

- [Lax–Milgram](TauCeti/Analysis/InnerProductSpace/LaxMilgram.lean) supplies the Hilbert space solution map for [the coercive equation](../PLaplaceComparison/Dirichlet.lean).
- [Directional integration by parts](TauCeti/Analysis/Calculus/LineDeriv/IntegrationByParts.lean) supplies the compact support and integral identities used in [the distributional argument](../PLaplaceComparison/WeakDivergence.lean).

- [Hopf–Rinow](TauCeti/Geometry/Manifold/Riemannian/Geodesic/HopfRinow.lean) supplies properness and minimizing segments in [Segment](../PLaplaceComparison/Segment.lean).
- [Rademacher](TauCeti/Geometry/Manifold/Riemannian/Rademacher.lean) gives almost everywhere differentiability in [Intrinsic](../PLaplaceComparison/Intrinsic.lean).
