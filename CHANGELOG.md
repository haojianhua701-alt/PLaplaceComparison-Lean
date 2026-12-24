# Update history

The public baseline is [a684d80](https://github.com/haojianhua701-alt/PLaplaceComparison-Lean/commit/a684d80a54d412fc0181548a2b56754d7443c377). The next seven records come from saved local archives. Their times are given in UTC. Each record lists the changes from the previous snapshot, the archived scope of verification and checksums. The archives are historical evidence and have no separate Git commit dates.

## Update 14 · Author order · 2026-12-24

The [manuscript](paper/PLaplaceComparison.pdf), [README](README.md) and [proof guide](VERIFICATION.md) now list Jian-Hua Hao first and Yu-Zhao Wang second. The funding footnote remains attached to Yu-Zhao Wang. The [verification record](logs/latest.md) and verification script use the revised PDF checksum.

## Update 13 · Sharp bounds and radial tests · 2026-12-23

The [abstract](paper/PLaplaceComparison.pdf#page=1) now presents the sharp bounds and rigidity result first. It explains how radial solutions on Euclidean balls test the local estimate and how the extremal solution on hyperbolic space tests completeness and the conformal curvature comparison. The exponent threshold remains in Theorem 1.4. The paper's body, statement numbering and Lean sources are unchanged.

## Update 12 · Abstract · 2026-12-23

The [abstract](paper/PLaplaceComparison.pdf#page=1) now distinguishes equality in the pointwise comparison from attainment of the optimal logarithmic gradient bound. For subcritical powers $f(s)=s^{p-1+d}$ with $d>0$, the extremal radial solution attains the latter bound exactly when $d>2(p-1)/(n-1)$. In this case the equality set is a single geodesic sphere. The abstract also specifies the normal direction in the conformal comparison.

The [proof guide](VERIFICATION.md) reflects five changes in pagination. The statements, proofs and Lean sources are unchanged.

## Update 11 · Variational formulation · 2026-12-23

The [opening of the paper](paper/PLaplaceComparison.pdf#page=1) derives the weak equation $-\Delta_p u=f(u)$ by varying the $p$-Dirichlet energy with potential $W$, where $W'=-f$. It then introduces the more general functional studied by Caffarelli, Garofalo and Segala in 1994. The [discussion of the Modica estimate](paper/PLaplaceComparison.pdf#page=3) gives the corresponding $\Phi$-Laplace equation.

The [verification record](logs/latest.md), [proof guide](VERIFICATION.md) and verification script use the new PDF checksum. The theorem statements, proofs and Lean sources are unchanged.

## Update 10 · Local gradient estimates · 2026-12-22

The [introduction](paper/PLaplaceComparison.pdf#page=4) now cites [Sun, Wang and Zhang, arXiv:2612.30576](https://arxiv.org/abs/2612.30576). Their Theorem 1.6 and Corollary 1.12 give bounds for the logarithmic gradient and the source throughout the subcritical Lane–Emden range. [Remark 1.1](paper/PLaplaceComparison.pdf#page=5) compares their Theorem 7.1 with the growth conditions in our local estimate.

The [proof guide](VERIFICATION.md), [verification record](logs/latest.md) and verification script now identify the revised PDF. The statement numbering, page references and Lean proofs are unchanged.

## Update 09 · Verification scope · 2026-12-20

The [scope note](VERIFICATION_SCOPE.md) groups the 27 incompletely verified statements by their mathematical dependencies. It separates external theorems, the work required to apply them, and paper-specific arguments. It explains why Proposition 4.7 is complete while Theorem 1.3 is still partial, and where the He–Sun–Wang classification enters Theorem 1.5.

[Page 39 of the paper](paper/PLaplaceComparison.pdf#page=39) links directly to the note. The PDF fingerprint and [verification record](logs/latest.md) have been updated. No Lean source, declaration or audit output changed. The number of complete results remains 14 of 41.

## Update 08 · [dc97b33](https://github.com/haojianhua701-alt/PLaplaceComparison-Lean/commit/dc97b334f93dee28e94658bf4456939a866999f4) · 2026-12-20

The [proof guide](VERIFICATION.md) counts **14 complete statements out of 41**, including Proposition 4.7 in polar coordinates. Four additional statements have regular-chart proofs and 23 have other partial proofs. All seven main theorems still have open steps. The [classical inputs](CLASSICAL_INPUTS.md) describe the hypotheses and the role of external mathematical results.

* [Continuation](DGVolume/CheckContinuation.txt) covers varying heights, exclusion of near-contact, sliding comparisons and local logarithmic estimates.
* [Rigidity](DGVolume/CheckRigidity.txt) includes the passage from (4.3) to a unique pole, the distance representation and the hyperbolic polar metric. It also covers the conformal factors and curve arguments.
* [Volume agreement](DGVolume/VolumeAgreement.lean) proves the equality of the Riemannian measures in the two libraries and transfers the integral equation to the standard chart.
* [Local and global estimates](DGVolume/CheckSource.txt) records the assumptions underlying rescaled comparison, the critical reduction, the source estimate and the passage from local data to sharp bounds.
* The [manuscript](paper/PLaplaceComparison.pdf) contains a partial-verification statement on page 39. The [latest verification record](logs/latest.md) lists the source inventories and saved checks. The [file comparison](logs/history/08-current.md) records the changes since archive 07.
* The published tree now places the geometric analysis extension in [DGVolume](DGVolume/README.md). The build instructions and integrity checks use this layout.

## Local archives

| UTC | Archive record | Complete labels at the time |
| --- | --- | ---: |
| 2026-12-18 03:17 | [01 · Radial and local arguments](logs/history/01-local.md) | 7 |
| 2026-12-19 06:53 | [02 · Lean 4.36.0 and Tau Ceti](logs/history/02-lean-4.36.md) | 7 |
| 2026-12-19 07:59 | [03 · Intrinsic weak formulation](logs/history/03-geometry.md) | 7 |
| 2026-12-19 08:06 | [04 · Volume comparison library](logs/history/04-dgvolume.md) | 7 |
| 2026-12-19 15:56 | [05 · Weak tests and manifold arguments](logs/history/05-manifold.md) | 11 |
| 2026-12-19 17:04 | [06 · Radial speed variation](logs/history/06-radial.md) | 13 |
| 2026-12-20 02:25 | [07 · Regular points and conformal calculations](logs/history/07-regularity.md) | 13 |

Records 05 and 06 used a strictly positive source in the saved statement for Lemma 2.6. Record 07 adds the nonnegative-source proof, including the zero minorant. The current guide links the latter declaration.
