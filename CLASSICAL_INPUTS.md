# Classical results and their domains of application

This note records mathematical dependencies for [the manuscript](paper/PLaplaceComparison.pdf). No Lean declaration in this project is created by treating a published statement as a proof. A citation can justify a step in the paper. To certify a Lean theorem unconditionally, the step must have a checked implementation or be eliminated. The types printed by the audits show exactly where data are still required.

The [scope note](VERIFICATION_SCOPE.md) identifies the work specific to the paper that remains after each reference is applied. The [numbered proof guide](VERIFICATION.md#coverage-by-manuscript-number) records the status of each result.

## 1. Interior regularity in §§2–3

Use the interior estimates in Gilbarg and Trudinger, [*Elliptic Partial Differential Equations of Second Order*](https://link.springer.com/book/10.1007/978-3-642-61798-0), Theorem 8.22, Corollary 8.36 with empty boundary portion and the interior Schauder estimates of Chapter 6. In the present application one needs the weak-solution form of the divergence estimates before applying the estimates for classical solutions.

Let $1<p<\infty$. Work near a point with $du\ne0$ for a positive $C^1$ weak solution with $f\in C^2((0,\infty))$. Shrink to a relatively compact coordinate ball on which $u$ belongs to a compact subinterval of $(0,\infty)$ and $0<c\le |du|_g\le C$. Write $J=(\det g)^{1/2}$, $q^2=g^{ij}\xi_i\xi_j$ and $A^i(x,\xi)=Jq^{p-2}g^{ij}\xi_j$. For every covector $\eta$,

$$
 A^i_{\xi_j}\eta_i\eta_j
 =Jq^{p-2}\left(|\eta|_g^2+(p-2)\frac{\langle\xi,\eta\rangle_g^2}{q^2}\right).
$$

The factors relative to $Jq^{p-2}|\eta|_g^2$ lie between $\min(1,p-1)$ and $\max(1,p-1)$. In particular the matrix is uniformly elliptic on this ball, including when $p<2$. The matrix and its coordinate derivatives are evaluated away from $\xi=0$.

* The local difference quotient argument starts from the integral equation and gives $u\in W^{2,2}_{\rm loc}$ on smaller balls. See [RegularWeak](DGVolume/RegularWeak.lean) and [RegularSecond](DGVolume/RegularSecond.lean).
* For $v=\partial_k u$ the differentiated distributional equation is
  $$
  -\partial_i(A^i_{\xi_j}(x,du)\partial_j v)
  =\partial_k(J f(u))+\partial_i(A^i_{x_k}(x,du)).
  $$
  Here $A^i_{x_k}$ differentiates the base point only. Both the scalar datum and the vector inside the divergence are locally bounded. On smaller balls they are respectively in $L^{q_0/2}$ and $L^{q_0}$ for $q_0>n$. Theorem 8.22 gives an interior Hölder exponent for $v$.
* The principal coefficients and the vector data are now Hölder continuous. Corollary 8.36 gives $v\in C^{1,\alpha}_{\rm loc}$ after decreasing the exponent if needed. Write the original equation in nondivergence form. Its principal coefficients and right hand side are now $C^{1,\alpha}$ locally, so interior Schauder regularity gives $u\in C^{3,\alpha}_{\rm loc}$.

This argument does not give $C^3$ across the critical set. For the logarithm one also uses $u>0$. For $U^{-1}$ the level must lie strictly between zero and the central height. The finite radial branch and the derivative of its inverse are proved in [ContinuationBand](DGVolume/ContinuationBand.lean). [NormalExtension](DGVolume/NormalExtension.lean) derives the Bochner identities and the Ricci contraction, conditional on the indicated regular representative. The final interior bootstrapping and transfer of the integral equation to every adapted chart still need Lean implementations.

## 2. Sobolev inequality on a ball in Lemma 2.2

The input is Saloff-Coste, [*Uniformly elliptic operators on Riemannian manifolds*](https://doi.org/10.4310/jdg/1214448748), J. Differential Geom. 36 (1992), 417–450, Theorem 3.1 and the proof of inequality (17) on [p. 443](https://pi.math.cornell.edu/~lsc/papers/uniformly-jdg.pdf#page=27).

For the application on a complete $n$-manifold use the Ricci lower bound $-(n-1)K^2 g$ on the comparison region, $Kr\le1$, $D=B_r(x)$ and $d\mu=dV_g/V_g(D)$. Use $N=n$ for $n>2$, and for $n=2$ fix $N>2$, for example $N=4$. With $\chi=N/(N-2)$ one obtains for compactly supported smooth functions

$$
 \left(\int_D |\psi|^{2\chi}\,d\mu\right)^{1/\chi}
 \le C(n,N)\int_D (r^2|\nabla\psi|^2+\psi^2)\,d\mu .
$$

The volume powers cancel since $1/\chi+2/N=1$. Extend to $H^1_0(D)$ by density. If $aI\le T\le bI$, $0<a\le b<\infty$, the right hand side is bounded by $C(n,N)\max(1,a^{-1})\mathcal B(\psi,\psi)$ for the paper's form $\mathcal B$. No global volume lower bound on the ball is needed. On the comparison band $1/2\le w\le3/2$, the two eigenvalues of $w^{p/2-1}A$ are $w^{p/2-1}$ and $(p-1)w^{p/2-1}$, so the uniform ellipticity constants can be chosen in terms of $p$.

The cited result supplies only the Sobolev inequality. The center drop, truncation argument and exclusion of near-contact are separate proofs in [DropTests](DGVolume/DropTests.lean), [LocalDropTest](DGVolume/LocalDropTest.lean) and [LocalDropBound](DGVolume/LocalDropBound.lean). Instantiation of these energy spaces, density and test identities for every required manifold ball remains a separate obligation. A lower bound known only on an open domain must hold on the whole region used by the local Sobolev and comparison theorems.

## 3. Critical classification in Theorem 1.5

Use He, Sun and Wang, [*Rigidity for the critical p-Laplace equation on Riemannian manifolds*](https://arxiv.org/pdf/2612.13249#page=3), Theorem 1.1. The hypotheses are a complete connected noncompact manifold without boundary, dimension $n\ge2$, $\mathrm{Ric}\ge0$, $1<p<n$, and a positive entire weak solution $v\in W^{1,p}_{\rm loc}$ of $-\Delta_p v=v^{p^*-1}$ with $p^*=np/(n-p)$. The theorem identifies the manifold with Euclidean space and the solution with an Aubin–Talenti bubble in the resulting coordinates. The theorem requires no global integrability, decay or boundedness hypothesis on $v$.

The following steps belong to the application.

1. Theorem 1.5 assumes $a=\sup u<\infty$. The first step is to prove $f(s)=c\,s^{p^*-1}$ on $(0,a]$ for some $c>0$. The radial implication of Lemma 4.11 is checked. [CriticalReduction](DGVolume/CriticalReduction.lean) gives the power identity by an alternative argument subject to the local inputs in [the proof guide](VERIFICATION.md#from-local-data-to-equality).
2. Exclude a compact manifold by testing with one. Set $v=c^{1/(p^*-p)}u$. If $t=c^{1/(p^*-p)}$, homogeneity gives $t^{p-1}c=t^{p^*-1}$. The theorem `Intrinsic.critical_normalization` in [GlobalWeak](PLaplaceComparison/GlobalWeak.lean) proves these conclusions for the weak equation once the source identity on the range is established. [VolumeConsequences](DGVolume/VolumeConsequences.lean) `critical_on_manifold` proves the reduction from the original weak formulation under the local comparison inputs. Local $C^1$ regularity ensures the required local Sobolev membership.
3. Apply the classification only now. [CriticalBubble](PLaplaceComparison/CriticalBubble.lean) verifies the profile derivative and the scalar gradient formula. The classification and the transport through the Riemannian isometry are not Lean theorems of this project.

This theorem cannot supply the sharp comparison or its rigidity for the general source with a negative Ricci lower bound.

## 4. Geometric identities and equality

The strong maximum principle in Gilbarg and Trudinger, Theorem 3.5, applies on connected coordinate neighborhoods with a uniformly elliptic principal part, bounded lower order coefficients locally and the applicable sign of the zero-order term. For the comparison one must first derive the differential inequality for $1-w$ at regular points. [ContactMinimum](DGVolume/ContactMinimum.lean) proves a local propagation statement using a barrier. Neither that argument nor the classical principle identifies the global metric.

See [Petersen, *Riemannian Geometry*, warped products](https://www.math.ucla.edu/~petersen/RG.pdf#page=120). For a smooth warped metric $ds^2+A(s)^2g_{\mathbb S^{n-1}}$ with $A>0$, the sectional curvatures of a radial plane and a tangential plane are $-A''/A$ and $(1-(A')^2)/A^2$. These are the coordinate expressions used in [FactorWarped](DGVolume/FactorWarped.lean). The proof operates away from poles and boundary radii. The extension across a pole, the identification of the Riemannian curvature with those expressions, and any global isometry require their own arguments. In particular a formula on the radial class cannot establish the estimate for every solution.
