# Proof guide

[Manuscript](paper/PLaplaceComparison.pdf) · [Statement index](paper/Numbered.lean) · [Reproduction instructions](README.md#reproduce-the-checks)

This is a **partial formalization** of the 41-page manuscript by Yu-Zhao Wang and Jian-Hua Hao. The table distinguishes an argument that Lean checks from an assumption that the argument still needs. In particular, no theorem in this repository constructs a Riemannian weak solution or proves the global comparison directly from a Ricci bound.

The manuscript snapshot has SHA-256
`2ac77cd4f8cb80fad319a05bf12975344dd4d3b711a5664fa0c4b0aa12eafa6d`.
Page numbers refer to the start of each statement. Theorem and corollary counters are independent.

## Coverage by manuscript number

The rows cover all 41 numbered theorems, lemmas, propositions and corollaries. A dash means that the statement is still open in this development. A named declaration records a checked step. The last column describes what is outside that step. Names in the table omit the common `PLaplace.` namespace.

### 1. Introduction and main results

| Result | Page | Checked argument | Remaining inputs or conclusions |
| --- | ---: | --- | --- |
| Theorem 1.1 | 4 | [Scale](PLaplaceComparison/Scale.lean) `growth_of_gap` supplies the growth hypothesis at zero cutoff | Local estimates on balls and the Liouville consequence |
| Theorem 1.2 | 5 | [Scale](PLaplaceComparison/Scale.lean) `gap_iff_growth` and `critical_source_locally_uniform` | Radial ODE stability, tests on expanding balls and the implication to the manifold estimate |
| Theorem 1.3 | 6 | [Contact](PLaplaceComparison/Contact.lean) `pole_to_regular` and `propagate`, [Bochner](PLaplaceComparison/Bochner.lean) `contact_rigidity` | Construction of the extremal profile, comparison, strong minimum principle and global isometry |
| Corollary 1.1 | 7 | [Flux](PLaplaceComparison/Flux.lean) `radial_derivative_lt` | Integration, the pole limit and transfer of the bound to the manifold |
| Theorem 1.4 | 7 | [Peak](PLaplaceComparison/Peak.lean) `Profile.subcritical`, `Profile.supercritical`, `Profile.peakBounds` and `normalizedPeakLimit` | Profile hypotheses, all derivative signs, the radius asymptotics and the integral remainder bound |
| Theorem 1.5 | 7 | [Critical](PLaplaceComparison/Critical.lean) `source_of_bounded_trajectory` | Passage from a bounded PDE solution to the radial system, radial bounds and Euclidean classification |
| Theorem 1.6 | 9 | [Conformal](PLaplaceComparison/Conformal.lean) `complete_factor_decreases`, `normal_comparison`, `normal_equality`, `radial_zero_iff_affine` and `complete_length_metric` | Geometric transformation laws, short-path estimates, endpoint analysis of the factors and global rigidity |
| Theorem 1.7 | 9 | [Conformal](PLaplaceComparison/Conformal.lean) `hemisphere_bound`, `hyperbolic_ball_bound`, `attained_hemisphere_bound` and `attained_ball_unbounded` | Radial realizability, identification of the two metrics and global equality cases |

### 2. The linearized operator and local estimates

| Result | Page | Checked argument | Remaining inputs or conclusions |
| --- | ---: | --- | --- |
| Lemma 2.1 | 11 | [Bochner](PLaplaceComparison/Bochner.lean) `power_coefficients` | Linearization, commutation of derivatives and Ricci term |
| Lemma 2.2 | 12 | — | Weak maximum principle on a ball |
| Lemma 2.3 | 13 | [Bochner](PLaplaceComparison/Bochner.lean) `correction_cancellation`, `trace_bound` | Differentiation of the PDE, identification of the weighted Hessian |
| Proposition 2.4 | 14 | — | Local logarithmic gradient and translated estimates |
| Lemma 2.5 | 14 | — | Weak test and integral inequality |
| Lemma 2.6 | 15 | — | Laplacian comparison and the radial integral bound |
| Proposition 2.7 | 15 | — | Smallness estimates for the critical and exponential sources |

### 3. Local gradient and height estimates

| Result | Page | Checked argument | Remaining inputs or conclusions |
| --- | ---: | --- | --- |
| Lemma 3.1 | 16 | [Bochner](PLaplaceComparison/Bochner.lean) `trace_split`, `trace_equality` | Inverse-variable equation and geometric contact identity |
| Lemma 3.2 | 17 | [Contact](PLaplaceComparison/Contact.lean) `strict_gap` at exact contact | Estimate in a neighborhood of contact |
| Lemma 3.3 | 18 | — | Radial initial value problem and continuous dependence |
| Lemma 3.4 | 19 | — | Finite first zero of Euclidean profiles |
| Lemma 3.5 | 19 | — | Large central values and speed bounds |
| Proposition 3.6 | 20 | — | Necessary growth bound and exponential obstruction |
| Lemma 3.7 | 20 | [Contact](PLaplaceComparison/Contact.lean) `continue_lt_one` | Continuity of the supremum and exclusion of contact by the PDE |
| Proposition 3.8 | 21 | — | Exclusion of a finite first zero by ball comparison |
| Lemma 3.9 | 22 | — | Selection and rescaling |
| Proposition 3.10 | 23 | — | Source estimate on a ball |
| Proposition 3.11 | 24 | — | Fast growth for $p\ge n$ |

### 4. Sharp comparison and rigidity

| Result | Page | Checked argument | Remaining inputs or conclusions |
| --- | ---: | --- | --- |
| Proposition 4.1 | 25 | — | Spectral necessary condition |
| Lemma 4.2 | 25 | — | Extremal central height and its semicontinuity |
| Proposition 4.3 | 26 | — | Global height bound |
| Proposition 4.4 | 26 | — | Inverse-variable distance comparison |
| Lemma 4.5 | 27 | [Contact](PLaplaceComparison/Contact.lean) `segment_saturation` and `pole_to_regular` | Existence of a minimizing segment and the ball and gradient comparisons |
| Lemma 4.6 | 27 | [Contact](PLaplaceComparison/Contact.lean) `propagate` and [Bochner](PLaplaceComparison/Bochner.lean) `contact_rigidity` | Local propagation via the elliptic operator and the geometric Hessian identity |
| Proposition 4.7 | 27 | — | Extension of the radial flow and identification of the metric |
| Corollary 4.1 | 28 | — | Extension of the source above a prescribed height |
| Lemma 4.8 | 29 | — | Differential equation for the speed as a function of height |
| Lemma 4.9 | 29 | [Flux](PLaplaceComparison/Flux.lean) `lemma_4_9` proves the two inequalities for radial primitives | Identification of the primitives with the volume and radial flux of $U$ |
| Corollary 4.2 | 30 | — | Strict comparison as curvature varies and phase monotonicity |
| Proposition 4.10 | 30 | — | Limits at the pole and at infinity |
| Lemma 4.11 | 34 | [Critical](PLaplaceComparison/Critical.lean) `pohozaev_vanishes` and `source_of_bounded_trajectory` | Derivation of the two first-order balances, the a priori bounds and range of the radial solution |

### 5. Intermediate Schouten curvature

| Result | Page | Checked argument | Remaining inputs or conclusions |
| --- | ---: | --- | --- |
| Proposition 5.1 | 36 | — | Weak Green identity and the distribution at the pole |
| Lemma 5.2 | 37 | — | Shooting argument and realization of the full interval of slopes |

## Reading the formal arguments

### The primitive and the dilation gap

[Scale.lean](PLaplaceComparison/Scale.lean) uses $m=p^*$ and $H(s)=f(s)/s^{p-1}$. The structure `Primitive` specifies $J(0)=0$, $J'=f$, continuity, positivity and monotonicity of the source, and $sf(s)\le mJ(s)$. For $0<p<m$ it proves that one uniform strict contraction of $J(s)/s^m$ under dilation is equivalent to a growth bound

$$
\frac{H(t)}{H(s)}\le A(t/s)^\beta,\qquad t\ge s>0,\quad 0<\beta<m-p .
$$

If the gap fails, the proof constructs a positive sequence $b_j$ with $f(b_j t)/f(b_j)\to t^{m-1}$ locally uniformly on the **open** positive half-line. The passage to solutions of the rescaled differential equation remains separate.

### From the pole to a regular contact

In [Contact.lean](PLaplaceComparison/Contact.lean), the ball inequality and the radial primitive identity first force the endpoint value $v(\gamma(R))=R$. The two one-Lipschitz inequalities then give $v(\gamma(t))=t$ along the segment. Equality of derivatives at an interior time follows by equality on a neighborhood. The variable `G` is a scalar gradient norm satisfying the two indicated directional inequalities. The proof never differentiates $U^{-1}$ at the pole.

[Flux.lean](PLaplaceComparison/Flux.lean) takes $m=n-1$ as a natural number, $S=\sinh(Kr)/K$ and $C=\cosh(Kr)$. The primitives $V,Z$ vanish at zero and have derivatives $S^m$ and $S^m g$ with $g=f\circ U$. The last bound is written $(m+1)C/S$, equal to $nK/\tanh(Kr)$.

### The threshold for the logarithmic slope

The structure `Peak.Profile` in [Peak.lean](PLaplaceComparison/Peak.lean) uses $a=p-1$, $D=(n-1)d$, $M=(n-1)K$ and $z=-U'/U$. The input includes the Riccati equation, the limit $M/a$, strict monotonicity of the phase ratio, and signs of the quadratic expression at local extrema. Below and at $D=2a$, Lean proves a strict pointwise upper bound and a least upper bound. Above it, under the power and hyperbolic identities, Lean proves that a unique positive global maximizing radius exists and that the maximum exceeds $M/a$.

For (1.30), `normalizedPeakLimit` takes the quadratic error bound and $E/(d-d_c)\to0$ as hypotheses. The proof derives the limit of $(C_d-L)/((d-d_c)E)$ with $E=e^{-2Kr_d}$. It does not estimate $r_d$.

### An alternative critical-growth argument

[Critical.lean](PLaplaceComparison/Critical.lean) replaces the limiting phase analysis in Lemma 4.11 with a bounded-growth contradiction. Write $t=\log r$, $\alpha=(n-p)/p$, $m=p^*$, $E=X^p$, $A=r^nJ(V)$, $B=r^nV f(V)$ and $Z=(Y/X)^{p-1}$. The inputs include the balances

$$
P'=\alpha(mA-B),\qquad EZ'=pP+B-pA .
$$

Assume $0<E\le D$, $0\le P\le CE$, $Z\le L$, $A\ge0$ and $B\le mA$. If $P(t_0)=P_0>0$, then $P$ is nondecreasing. For $t\ge t_0$ the function $W=\alpha P_0Z+CP$ satisfies

$$
EW'=\alpha P_0\big(pP+(m-p)A\big)+(CE-P_0)P'
\ge \alpha pP_0^2 .
$$

The mean value theorem contradicts the upper bound on $W$. Thus $P=0$. Given the radial range and continuity, the source must satisfy $sf(s)=mJ(s)$ throughout $(0,b]$. Differentiating $J(s)/s^m$ and applying the mean value theorem now identifies $f(s)=cs^{m-1}$. This argument stops before the classification of the underlying manifold.

### Curvature and the role of realizability

[Conformal.lean](PLaplaceComparison/Conformal.lean) begins with the scalar contraction of the geometric change formula and the trace identity. It derives the defect comparison and its equality conditions. For $p>2$ the fixed-height problem reduces to minimizing

$$
a(y^{1-p/2}-y)-b(1-y),\qquad 0<y\le1.
$$

Lean checks the minimizer, the threshold $pa\ge 2b$, and the conditional sharpness statements. The hypothesis `realize` in the last two comparison theorems asks for all slopes at zero curvature excess. Establishing it on hyperbolic space requires Lemma 5.2. The completeness proof is expressed for two metric spaces using the primitive length inequality and a short-distance comparison.

## Interpreting the audit

`lake build` elaborates and checks the proof files. `lake env lean Audit.lean` rejects local axioms and follows theorem dependencies, including private proofs and generated theorem declarations. Its internal counts can exceed the number of named public results. The audit accepts only `propext`, `Classical.choice` and `Quot.sound`. A successful audit does not remove hypotheses or verify the translation from the manuscript. To review that translation, compare the output of `lake env lean paper/Numbered.lean` with the PDF and the input structures above.
