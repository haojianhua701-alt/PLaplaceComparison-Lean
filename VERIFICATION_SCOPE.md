# Scope of the Lean formalization

[Paper, p. 39](paper/PLaplaceComparison.pdf#page=39) · [All 41 statements](VERIFICATION.md#coverage-by-manuscript-number) · [References and hypotheses](CLASSICAL_INPUTS.md) · [Verification logs](logs/latest.md)

**The formalization is partial.** Of the 41 numbered statements, 14 have complete proofs in the formulations recorded in the proof guide. Four more have regular-coordinate calculations and 23 have other partial proofs. All seven main theorems still have steps outside the checked development.

The remaining work includes both results from the literature and arguments specific to this paper. For example, the classification used in Theorem 1.5 applies to an equation with a prescribed critical power. The paper starts with a general source. Showing that the source must equal that power on the range of the solution is a separate part of the argument.

## Which steps come from the literature?

| Mathematical input | Where it applies | What still has to be shown in this problem |
| --- | --- | --- |
| Interior elliptic regularity, including the estimates of Gilbarg and Trudinger | Near a point where $du\ne0$, shrink the ball so that the gradient is bounded above and away from zero. The source in the paper is $C^2$ on positive heights. | The [weak second derivative estimate](DGVolume/VolumeConsequences.lean) gives local $W^{2,2}$ control. The regularity argument up to $C^3$ for the Bochner calculations remains to be formalized. No such conclusion is asserted across the critical set. |
| Saloff-Coste’s local Sobolev inequality | Normalized Riemannian volume on balls with a lower Ricci bound on the required comparison region and $Kr\le1$ | Build the energy space, justify truncations and admissible tests, and obtain uniform constants on the balls selected in the proof. |
| Strong maximum principle | Connected regular neighborhoods with uniform ellipticity and the requisite sign and coefficient bounds | The [local barrier proof](DGVolume/ContactMinimum.lean) is checked. Applying it to the inverse profile requires the differential inequality and compatible coordinates at contact. |
| He–Sun–Wang’s critical classification | Complete, connected, noncompact, boundaryless manifold, nonnegative Ricci curvature, $1<p<n$, positive entire weak solution of the normalized critical equation | Derive the power law and normalize the equation before applying the classification. Transfer the gradient formula along the resulting isometry afterwards. |
| Warped product curvature formulas | A smooth metric $ds^2+A(s)^2g_{\mathbb S^{n-1}}$ where $A>0$ | Identify the computed expressions with the actual conformal curvature, handle the endpoints and establish the global equality and sharpness statements. |

The [reference notes](CLASSICAL_INPUTS.md) give the sources, theorem numbers and domains of application. A paper may invoke a published theorem after checking its hypotheses. In Lean, a citation alone supplies no proof term. When a formal statement takes local analytic data as input, the audit certifies the implication with those inputs. It does not certify their existence for all solutions of the original equation.

## Why several statements have the same gap

The proof starts with a positive $C^1$ weak solution of $-\Delta_p u=f(u)$. [VolumeAgreement](DGVolume/VolumeAgreement.lean) identifies the two libraries’ Riemannian measures and transfers the weak equation to an ordinary chart. The [Bochner calculation](DGVolume/NormalExtension.lean) identifies the curvature contraction for a scalar of class $C^3$ at a regular point. The local estimates also use coordinates adapted to the gradient, selected radii and changes of scale. The next steps depend on the following inputs, whose full types appear in the [local estimates report](DGVolume/CheckSource.txt) and the [rigidity report](DGVolume/CheckRigidity.txt).

* `ShiftCharts` and `Frames` specify the local data for logarithms and shifted solutions. The same estimates must apply uniformly as the center, radius and shift vary.
* `BallForms` asks for local realizations of the Sobolev inequality, integration by parts and the linearized operator on rescaled balls. Its present quantifiers include $C^1$ sources. An argument for $C^2$ sources alone leaves a mismatch. One must either establish the required regularity in that range or restrict the construction and check every application, including the approximations.
* `EqualityCharts` supplies local coordinate descriptions at contact. The weak equation in an adapted chart and the transformation of the second-order operator between frames still need to be obtained from the manifold hypotheses.

These are shared requirements. For instance, an unresolved step in the local estimate also affects a global comparison that uses it. The 27 incomplete entries therefore overlap.

## Theorem 1.3 and Proposition 4.7 have different starting points

Let $U$ be the maximal radial profile, $b_K=U(0)$ and $v=U^{-1}(u)$. [`comparison_from_local`](DGVolume/SharpManifold.lean) derives the maximal height, the sharp comparison

$$
u\le b_K,\qquad \lvert\nabla u\rvert\le -U'(v),\qquad
\lvert v(x)-v(y)\rvert\le d_g(x,y),
$$

and the equality implication under the local inputs above and $C^3$ regularity on the regular set. This covers the branch with a bound on $sf'(s)/f(s)$ under the stated growth conditions, and the branch $p>n$. For $p=n$ with $f'/f\to\alpha>0$, [the global argument](DGVolume/GlobalComparison.lean) still requires prior boundedness. The corresponding estimate on manifold balls in Proposition 3.11 remains open in Lean.

**Lemma 4.6** starts from equality at a regular point. The [contact argument](DGVolume/ContactPropagation.lean) uses the local representations to propagate equality and obtain the system on the regular component. Establishing those representations for general weak solutions is part of the outstanding work.

**Proposition 4.7** explicitly assumes the system (4.3) on one nonempty regular component,

$$
\lvert\nabla v\rvert=1,\qquad
\nabla^2v=K\coth(Kv)(g-dv\otimes dv).
$$

[`proposition_4_7`](DGVolume/PoleStatement.lean) derives a unique pole $o$, the identity $v=d_g(o,\cdot)$ and $u=U(d_g(o,\cdot))$. A global diffeomorphism, the unit radial speed, vanishing mixed terms and the angular metric give the hyperbolic metric in polar coordinates. This is the checked formulation of the geometric conclusion. The proof does not assume the pole or radial representation. [`model_realizes`](DGVolume/ModelEquality.lean) proves attainment from the radial representation and the polar rays. Realizing the model as a global weak solution is a separate task for Theorem 1.3.

## Where the critical classification enters Theorem 1.5

The theorem assumes $a=\sup_M u<\infty$. It does not assume that the supremum is attained. Write $p^*=np/(n-p)$. There are three distinct steps.

1. **Reduction of the source.** Under the stated local analytic inputs, [`critical_on_manifold`](DGVolume/VolumeConsequences.lean) uses the inequality $sf(s)\le p^*\int_0^s f(t)\,dt$ to obtain $f(s)=cs^{p^*-1}$ for $0<s\le a$, with $c>0$. This conclusion makes no claim about $s>a$. The proof also gives noncompactness and the normalized weak equation for $v=c^{1/(p^*-p)}u$.
2. **External classification.** Now $-\Delta_p v=v^{p^*-1}$. The paper invokes [He, Sun and Wang, Theorem 1.1](CLASSICAL_INPUTS.md#3-critical-classification-in-theorem-15) to identify Euclidean space and the Aubin–Talenti profile. This result is external to the Lean development.
3. **Return to the original solution.** [CriticalBubble](PLaplaceComparison/CriticalBubble.lean) verifies the scalar derivative and gradient identity for the explicit profile. The passage through the Riemannian isometry to the original solution remains to be formalized.

## Other arguments specific to the paper

### Local estimates and their criterion

The continuation and selection arguments for Lemmas 3.7 and 3.9 and Propositions 3.8 and 3.10 lead to the [center source estimate](DGVolume/LocalSource.lean). [SourceBounds](DGVolume/SourceBounds.lean) derives the local estimate and Liouville consequence with the local inputs. [Criterion](DGVolume/Criterion.lean) treats the necessity of the strict dilation gap in Theorem 1.2. Sufficiency still uses Theorem 1.1, and the Euclidean specialization requires matching the test spaces.

### The peak in Theorem 1.4

For $f(s)=s^{p-1+d}$ let $z=-U'/U$ and $d_c=2(p-1)/(n-1)$. [Peak](PLaplaceComparison/Peak.lean) derives the threshold alternative and uniqueness of a global maximizer above the limiting slope under the indicated profile and tail hypotheses. One must still derive the phase monotonicity and extremum sign conditions for the actual radial solution, establish the full derivative signs and nondegeneracy, and prove the two-sided estimate $r_d\asymp(d-d_c)^{-1}$ as $d\downarrow d_c$. For $C_d=z(r_d)$ and $L=(n-1)K/(p-1)$ the paper claims

$
\lim_{d\downarrow d_c}\frac{(C_d-L)e^{2Kr_d}}{d-d_c}
=\frac{2L}{d_c(1+d_c)}.
$

The last limiting argument in `normalizedPeakLimit` uses decay and a quadratic remainder bound as inputs. Proving those estimates for the maximal profile is part of the paper’s argument.

### Conformal geometry in Theorems 1.6 and 1.7

[FactorComparison](DGVolume/FactorComparison.lean) relates the inverse-profile chart to the distance bound. The normal component of the intermediate Schouten tensor still requires the weak equation in the adapted coordinates. [FactorLength](DGVolume/FactorLength.lean) proves a completeness implication under curve hypotheses. One must check those hypotheses for the length metric of $\widetilde g=\rho(v)^2g$. The [radial extremum calculation](DGVolume/FactorWarped.lean) and [equality factors](DGVolume/FactorEndpoints.lean) address the model. The radial calculation includes the minimization for $p>2$ and the absence of a finite lower bound for the ball factor in that range under the stated hypotheses. For Theorem 1.7 the remaining geometric work includes passing from those expressions to actual curvatures and proving the stated optimality at each height for the full class of solutions.

In Proposition 5.1, [`green_from_distance`](DGVolume/FactorGreen.lean) gives the weak identity and sign away from the pole under the distance estimate. [`polar_distribution`](PLaplaceComparison/GreenFlux.lean) computes the mass in polar variables. Identifying the distribution on the original manifold with $\lvert\mathbb S^{n-1}\rvert\delta_o$ requires rigidity and the change of volume in the polar integral.

## Index of the 27 incomplete statements

Each statement appears once below, grouped by the part of the proof where a reader can inspect its outstanding hypotheses. The [numbered guide](VERIFICATION.md#coverage-by-manuscript-number) gives the checked declarations and remaining work for each entry.

| Part of the argument | Statements | Count |
| --- | --- | ---: |
| Differential identities in regular coordinates | Lemmas 2.1, 2.3, 3.1, 3.2 | 4 |
| Local estimates and growth criterion | Theorems 1.1, 1.2, Lemma 2.2, Propositions 2.4, 2.7, Lemmas 3.7, 3.9, Propositions 3.8, 3.10 | 9 |
| Height, distance and equality | Theorem 1.3, Corollaries 1.1, 4.1, Propositions 3.11, 4.3, 4.4, 4.10, Lemmas 4.5, 4.6 | 9 |
| Peak and critical classification | Theorems 1.4, 1.5 | 2 |
| Conformal curvature and Green flux | Theorems 1.6, 1.7, Proposition 5.1 | 3 |

The [audit reports](logs/latest.md) check the dependencies of the formal declarations. They do not decide whether a Lean statement has exactly the hypotheses and conclusions intended in the paper. The scope assessment above comes from comparing those statements with the manuscript.
