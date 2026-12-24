# Proof guide

[Manuscript](paper/PLaplaceComparison.pdf) · [What remains and why](VERIFICATION_SCOPE.md) · [Statement index](paper/Numbered.lean) · [Reproduction instructions](README.md#reproduce-the-checks)

This is a **partial formalization** of the 41-page manuscript by Jian-Hua Hao and Yu-Zhao Wang. The table distinguishes proved implications from the hypotheses still needed to apply them. All seven introductory theorems have outstanding steps. Consult the [mathematical inputs](CLASSICAL_INPUTS.md) for classical results used by the paper.

The manuscript snapshot has SHA-256
`101ae51a0811553c4594c9bdd74cccd70a19545042871c8a70bab75d985887f9`.
Page numbers refer to the start of each statement. Theorem and corollary counters are independent.

## Coverage by manuscript number

The rows follow all 41 numbered theorems, lemmas, propositions and corollaries in order. The last column gives each result’s scope. Names omit the common `PLaplace.` namespace.

Fourteen statements are marked **Complete**. Nine concern the radial equation. Four are Lemmas 2.5 and 2.6 and Propositions 3.6 and 4.1. Their manifold proofs start with smooth compactly supported tests in [SmoothResults](DGVolume/SmoothResults.lean) and [ZeroSourceBall](DGVolume/ZeroSourceBall.lean). See [CheckDensity](DGVolume/CheckDensity.txt) and [CheckLocal](DGVolume/CheckLocal.txt) for the full types. For Lemma 2.6 use the latter report, which covers nonnegative sources. Proposition 4.7 is checked from its displayed hypothesis (4.3) in [PoleStatement](DGVolume/PoleStatement.lean). Four further statements marked **Regular chart** give differential computations with smooth local representatives. The remaining 23 entries have no proof of the full statement. For Lemmas 3.3–3.5 and 4.2 the input consists of parameter and source data. The proofs construct the solutions. For Lemmas 4.8, 4.9 and 4.11 the paper starts with an entire positive radial profile. The corresponding [Lean statements](PLaplaceComparison/Manuscript.lean) display the equation and the pole data. The proofs derive the sign of the derivative, the inverse profile, the endpoint limits and the bounds on the Pohozaev function. [Numbered.lean](paper/Numbered.lean) prints the types and axiom dependencies of the seven radial lemmas and the four regular chart results, as well as the definitions bundling the data.

### 1. Introduction and main results

| Result | Page | Checked argument | Remaining inputs or conclusions |
| --- | ---: | --- | --- |
| Theorem 1.1 | 5 | [SourceBounds](DGVolume/SourceBounds.lean) derives the local estimate and the Liouville conclusion from the center estimate, the selection argument and the shifted logarithm | Construct the local Sobolev and chart data in `BallForms` and `ShiftCharts` with uniform constants |
| Theorem 1.2 | 5 | [Criterion](DGVolume/Criterion.lean) derives (iv) from either Euclidean bound on radial tests. [Scale](PLaplaceComparison/Scale.lean) proves the equivalence between the dilation gap and a subcritical growth bound | The implication from the growth estimate to (iii) depends on Theorem 1.1. The Euclidean specialization of (iii) also needs the test-space identification |
| Theorem 1.3 | 6 | [SharpManifold](DGVolume/SharpManifold.lean) derives the maximal height, sharp gradient and distance bounds, and the global polar metric at equality in the slope-controlled and $p>n$ cases. [GlobalComparison](DGVolume/GlobalComparison.lean) also covers the exponential branch given bounded height and local data. [ModelEquality](DGVolume/ModelEquality.lean) derives attainment directly from the radial representation and the unit-speed polar rays | Realize the analytic data, regularity and contact charts for arbitrary weak solutions. Prove boundedness in the exponential $p=n$ branch and realize the model as a global weak solution. See the [input inventory](#from-local-data-to-equality) |
| Corollary 1.1 | 7 | [GlobalComparison](DGVolume/GlobalComparison.lean) proves the manifold integral bound and its equality criterion under local hypotheses, and the least coefficient in the radial class. [GlobalRigidity](DGVolume/GlobalRigidity.lean) treats contact | Discharge the outstanding inputs of Theorem 1.3 and realize the extremal radial profile as a geometric model solution |
| Theorem 1.4 | 7 | [Peak](PLaplaceComparison/Peak.lean) `Profile.subcritical`, `Profile.supercritical`, `Profile.peakBounds` and `normalizedPeakLimit` | Derive the phase monotonicity and extremum signs for the actual profile, the full derivative signs, nondegeneracy, peak-radius asymptotics and the integral remainder bound |
| Theorem 1.5 | 8 | [VolumeConsequences](DGVolume/VolumeConsequences.lean) `critical_on_manifold` joins the [power identity](DGVolume/CriticalReduction.lean) to noncompactness and the normalized weak equation, using the original volume and local input data. [CriticalBubble](PLaplaceComparison/CriticalBubble.lean) differentiates the bubble | Realize the local data and transfer the gradient along the isometry from the [external classification](CLASSICAL_INPUTS.md) |
| Theorem 1.6 | 9 | [FactorComparison](DGVolume/FactorComparison.lean) constructs the inverse-profile chart from the distance bound at regular points. [FactorLength](DGVolume/FactorLength.lean) proves the metric completeness argument from curve estimates. [FactorEndpoints](DGVolume/FactorEndpoints.lean) treats model factors | Establish the weak pullback and the global comparison inputs. Verify the curve hypotheses in the actual conformal metric and identify its curvature and equality cases globally |
| Theorem 1.7 | 10 | [ConformalComparison](DGVolume/ConformalComparison.lean) gives the normal comparisons. [FactorWarped](DGVolume/FactorWarped.lean), [FactorExtrema](DGVolume/FactorExtrema.lean) and [FactorEndpoints](DGVolume/FactorEndpoints.lean) compute warped expressions, extrema and equality factors | Realize the estimates for all solutions, pass from the warped sectional formulas to the actual metrics and establish the global model and optimality statements |

### 2. The linearized operator and local estimates

| Result | Page | Checked argument | Remaining inputs or conclusions |
| --- | ---: | --- | --- |
| Lemma 2.1 | 11 | [NormalExtension](DGVolume/NormalExtension.lean) `Normal.lemma_2_1_intrinsic` identifies the curvature contraction in the three identities with the trace of the Levi-Civita curvature. The local coordinates, commuting vector fields and orthonormal basis are constructed. [Linearization](PLaplaceComparison/Linearization.lean) proves the flux derivative | Regular chart. This requires a $C^3$ scalar. Its application to a $C^1$ weak solution still needs interior regularity |
| Lemma 2.2 | 12 | [DropSpace](DGVolume/DropSpace.lean) constructs the Dirichlet solution. [DropTests](DGVolume/DropTests.lean) `Dirichlet.Drop.Space.center_ball` proves a uniform drop from ellipticity, a normalized local Sobolev inequality and Sobolev calculus | Realize that Hilbert space and its truncation and density rules on a Riemannian ball. Obtain the Sobolev constant and exponent from the Ricci assumption |
| Lemma 2.3 | 13 | [WeakIdentities](PLaplaceComparison/WeakIdentities.lean) `weak_lemma_2_3` and [LogCorrection](PLaplaceComparison/LogCorrection.lean) derive the corrected divergence identity from the integral equation, for either sign of the source | Regular chart. The representative $v$ is $C^3$ at the point. [RegularDifference](DGVolume/RegularDifference.lean) and [RegularSecond](DGVolume/RegularSecond.lean) give local $L^2$ weak second derivatives in the original chart. Interior regularity up to $C^3$ remains open |
| Proposition 2.4 | 14 | [LocalDropEstimate](DGVolume/LocalDropEstimate.lean) proves the logarithmic exclusion and the shift argument. [LocalDropGlobal](DGVolume/LocalDropGlobal.lean) derives both manifold bounds under `AtScale` data | Realize the normalized Sobolev space, ellipticity, chart and test identities on each selected ball |
| Lemma 2.5 | 14 | [SpectralRicci](DGVolume/SpectralRicci.lean) `VolumeTransfer.lemma_2_5` gives the integral inequality for compactly supported Lipschitz cutoffs on open domains | Complete. See `lemma_2_5_smooth` and the test extension below |
| Lemma 2.6 | 15 | [ZeroSourceBall](DGVolume/ZeroSourceBall.lean) `VolumeTransfer.lemma_2_6_nonneg_smooth` derives the ball estimate from the smooth-test equation and the nonnegative radial minorant. [FirstSource](DGVolume/FirstSource.lean) handles an initial interval of zero source | Complete. The argument includes the identically zero minorant. The older `lemma_2_6_smooth` covers the strictly positive source case |
| Proposition 2.7 | 15 | [SmallDensity](DGVolume/SmallDensity.lean) derives the volume ratio from the Ricci bound and proves the small-energy argument. [SmallOscillation](DGVolume/SmallOscillation.lean) proves the two estimates under the local frame conditions, including the density bound for real exponential solutions | Construct the required frames on the selected subballs, for the exponential shift as well. Relate the energy hypothesis to integrability in the Lean formulation |

### 3. Local gradient and height estimates

| Result | Page | Checked argument | Remaining inputs or conclusions |
| --- | ---: | --- | --- |
| Lemma 3.1 | 16 | [WeakIdentities](PLaplaceComparison/WeakIdentities.lean) `weak_lemma_3_1` and [InverseComparison](PLaplaceComparison/InverseComparison.lean) derive the inverse equation, the maximum inequality and the contact identity | Regular chart. The input represents the unknown as $U(v)$ with $U^{\prime}<0$ and both functions $C^3$ locally at the chosen points |
| Lemma 3.2 | 17 | [WeakIdentities](PLaplaceComparison/WeakIdentities.lean) `weak_lemma_3_2` and [ContactBand](PLaplaceComparison/ContactBand.lean) derive the contact estimate with a uniform constant from the weak equation and the radial flux ODE | Regular chart. [NormalExtension](DGVolume/NormalExtension.lean) obtains the directional Ricci bound from the tensor bound. Still requires regularity and the passage to the weak equation in the adapted chart |
| Lemma 3.3 | 18 | [InitialValue](PLaplaceComparison/InitialValue.lean) `lemma_3_3` includes existence, uniqueness, strict decrease, the endpoint alternative and continuous dependence including the shooting speed at zero | Complete for the radial equation. The source convergence hypothesis is weakened to pointwise convergence on positive heights for monotone data |
| Lemma 3.4 | 19 | [EuclideanCrossing](PLaplaceComparison/EuclideanCrossing.lean) `lemma_3_4` constructs the solution at arbitrary positive height and proves finite crossing with negative left derivative | Complete. No initial branch or finite endpoint is supplied as data |
| Lemma 3.5 | 19 | [Shooting](PLaplaceComparison/Shooting.lean) `lemma_3_5` proves uniform crossing and divergence of the speeds over the low levels in both cases | Complete. The minimum is expressed by an eventual lower bound at every radius with height at most $a$ |
| Proposition 3.6 | 20 | [EuclideanObstruction](DGVolume/EuclideanObstruction.lean) derives the necessary bound and realizes the exponential counterexample. [ManifoldObstruction](DGVolume/ManifoldObstruction.lean) excludes a positive entire solution | Complete. The Euclidean examples satisfy the identity for C¹ tests. See also `proposition_3_6_entire_smooth` |
| Lemma 3.7 | 20 | [ContinuationEnvelope](DGVolume/ContinuationEnvelope.lean) proves continuity and first contact. [ContinuationPatch](DGVolume/ContinuationPatch.lean) excludes near-contact using local weak data | Construct the local data and check the passage to the full setting of the lemma |
| Proposition 3.8 | 22 | [ExpandingComparison](DGVolume/ExpandingComparison.lean), [ExpandingGap](DGVolume/ExpandingGap.lean) and [ExpandingExclusion](DGVolume/ExpandingExclusion.lean) exclude a finite first zero via moving inverse profiles on expanding balls | Produce the uniform local realizations in `ExpandingCharts` from the hypotheses of the proposition |
| Lemma 3.9 | 22 | [LocalDropSelection](DGVolume/LocalDropSelection.lean) eliminates bounded scales, derives the gradient control, rescales the weak equation and extracts the limiting data | Realize `ShiftCharts` uniformly and reconcile the scaled formulation with all the geometric data of the lemma |
| Proposition 3.10 | 23 | [LocalSource](DGVolume/LocalSource.lean) proves `Selection.proposition_3_10` by contradiction using [FlatExclusion](DGVolume/FlatExclusion.lean). `CenterControl` is its conclusion | Construct `BallForms` and the `ShiftCharts` component of `ManifoldData` |
| Proposition 3.11 | 24 | [RangedProfiles](DGVolume/RangedProfiles.lean) proves first crossing and uniform speed divergence for bounded nonnegative curvature parameters. [SuperBall](DGVolume/SuperBall.lean) proves the ball estimate for $p>n$. See the [audit](DGVolume/CheckHeights.txt) | The case $p=n$ for general solutions on a manifold ball |

### 4. Sharp comparison and rigidity

| Result | Page | Checked argument | Remaining inputs or conclusions |
| --- | ---: | --- | --- |
| Proposition 4.1 | 25 | [SpectralRicci](DGVolume/SpectralRicci.lean) `VolumeTransfer.proposition_4_1` derives the sharp spectral obstruction directly from the Ricci lower bound and the positive solution | Complete. See `proposition_4_1_smooth`. The proof derives volume growth and the exponential cutoff estimates |
| Lemma 4.2 | 25 | [MaximalProfile](PLaplaceComparison/MaximalProfile.lean) `lemma_4_2` gives the small interval, the maximum and upper semicontinuity in all three growth regimes | Complete. The spectral endpoint uses the rate hypothesis from the manuscript |
| Proposition 4.3 | 26 | [SourceBounds](DGVolume/SourceBounds.lean) and [GlobalSuper](DGVolume/GlobalSuper.lean) give boundedness in the slope-controlled and $p>n$ branches. [ContinuationSharp](DGVolume/ContinuationSharp.lean) yields sharp height under the local comparison hypotheses | Realize the local data and prove initial boundedness in the exponential $p=n$ case |
| Proposition 4.4 | 26 | [ContinuationSharp](DGVolume/ContinuationSharp.lean) gives the inverse distance estimate by moving the comparison height and curvature. [GlobalComparison](DGVolume/GlobalComparison.lean) applies it to the manifold equation | Supply the local data and prior boundedness where necessary |
| Lemma 4.5 | 27 | [ContactBall](DGVolume/ContactBall.lean) and [GlobalComparison](DGVolume/GlobalComparison.lean) derive regular contact including contact at maximal height | Discharge the hypotheses for the global distance and height estimates |
| Lemma 4.6 | 27 | [ContactPropagation](DGVolume/ContactPropagation.lean) and [ContactSystem](DGVolume/ContactSystem.lean) derive the unit and Hessian system on the component. [GlobalRigidity](DGVolume/GlobalRigidity.lean) implements the implication from contact | Realize `EqualityCharts`, including the weak pullback and frame transitions, and establish regularity and the global estimates |
| Proposition 4.7 | 28 | [PoleStatement](DGVolume/PoleStatement.lean) `VolumeTransfer.proposition_4_7` derives the unique pole, distance representation, radial profile and global polar metric from (4.3). [RigidityMetric](DGVolume/RigidityMetric.lean) includes the angular metric and the realization of sphere tangents | Complete. The target uses a global diffeomorphism with the hyperbolic metric in polar coordinates. The hypothesis (4.3) belongs to this proposition, and deriving it at contact belongs to Lemma 4.6 |
| Corollary 4.1 | 28 | [HeightExtension](PLaplaceComparison/HeightExtension.lean) constructs a smooth extension of the source on positive heights, proves the uniform radial bound and identifies the largest admissible height below the threshold. [Intrinsic](PLaplaceComparison/Intrinsic.lean) transfers the weak equation on the range | The comparison and rigidity for arbitrary manifold solutions in Theorem 1.3 |
| Lemma 4.8 | 29 | [Phase](PLaplaceComparison/Phase.lean) `lemma_4_8` proves the full phase equation, regularity and endpoint conditions for any positive entire hyperbolic radial profile | Complete for the radial profile in the statement. Its construction at maximal height is separate |
| Lemma 4.9 | 29 | [Hyperbolic](PLaplaceComparison/Hyperbolic.lean) `lemma_4_9` proves both inequalities with the actual integral and derivative | Complete for the given radial solution |
| Corollary 4.2 | 30 | [StrictCurvature](DGVolume/StrictCurvature.lean) proves strict comparison for all common levels and the monotonicity of the quotient for power sources. See the [two signatures and the audit](DGVolume/CheckCurvature.txt) | Complete. The proof uses radial equations and continuous dependence |
| Proposition 4.10 | 30 | [MaximalProfile](PLaplaceComparison/MaximalProfile.lean) proves the two limits. [GlobalComparison](DGVolume/GlobalComparison.lean) proves the manifold bound with the least radial coefficient given the comparison inputs | Realize the analytic inputs and the extremal model in the full geometric class |
| Lemma 4.11 | 34 | [Signed](PLaplaceComparison/Signed.lean) `critical_source` and [RadialCritical](PLaplaceComparison/RadialCritical.lean) `lemma_4_11` | Complete under the entire positive radial solution hypothesis of the lemma |

### 5. Intermediate Schouten curvature

| Result | Page | Checked argument | Remaining inputs or conclusions |
| --- | ---: | --- | --- |
| Proposition 5.1 | 36 | [FactorGreen](DGVolume/FactorGreen.lean) derives the weak relation from the distance bound. [GreenFlux](PLaplaceComparison/GreenFlux.lean) computes the pole mass in polar variables | Obtain the distance estimate for arbitrary solutions and transport the polar integral to Riemannian volume in the rigidity case |
| Lemma 5.2 | 37 | [AllSlopes](DGVolume/AllSlopes.lean) proves the exact interval of entire central heights and realizes every speed, including the zero speed at the top. See the [audit](DGVolume/CheckSlopes.txt) | Complete. The initial-height variation, strict sign at a first zero, connectedness and speed comparison are derived |

## Reading the formal arguments

### From local data to equality

The following files record which estimates depend on a local implementation and which implications are already geometric theorems.

1. [LocalDropTest](DGVolume/LocalDropTest.lean), [LocalDropBound](DGVolume/LocalDropBound.lean) and [LocalDropEstimate](DGVolume/LocalDropEstimate.lean) test the superlevel inequality and derive the decrease at the center. The input includes a Hilbert space with weak gradients, cutoff and truncation rules, a normalized local Sobolev inequality, ellipticity, and coordinate identities. A proof that these data exist uniformly on the required Riemannian balls is missing. In Proposition 2.7 the estimate called `Conditional` is derived in `SmallDensity.conditional`. The remaining inputs to `proposition_2_7_power` and `proposition_2_7_exponential` include `Frames` and integrability of the density. In the power case the use of the equation is entirely through the frame data.
2. [LocalDropSelection](DGVolume/LocalDropSelection.lean) includes the weak equation on the original manifold in `ManifoldData`. Its field `ShiftCharts` concerns the logarithms of shifted solutions. [FlatExclusion](DGVolume/FlatExclusion.lean) defines `BallForms` for rescaled balls and crossing profiles. The local realization requires the weak pullback, the coordinate representation of the linearized operator and regularity on the active set. The quantified version includes sources of class $C^1$. The classical bootstrap for $C^2$ sources in [Classical inputs](CLASSICAL_INPUTS.md) does not establish that general statement. These data must be constructed or the interface must be restricted to the sources actually used.
3. [LocalSource](DGVolume/LocalSource.lean) derives the center bound by excluding a limiting flat problem. [SourceBounds](DGVolume/SourceBounds.lean) uses it for local estimates and boundedness. [ContinuationSharp](DGVolume/ContinuationSharp.lean) and [GlobalComparison](DGVolume/GlobalComparison.lean) pass to the largest admissible height and the sharp comparison. For $p=n$ with exponential growth the latter theorem still takes boundedness of the solution as input.
4. [GlobalRigidity](DGVolume/GlobalRigidity.lean) uses `EqualityCharts` for the weak equation and coordinate changes near contact. The [propagation proof](DGVolume/ContactPropagation.lean) derives the system on the regular component. [PoleStatement](DGVolume/PoleStatement.lean) starts directly at the hypothesis of Proposition 4.7. It uses a continuous extension of the inverse above the central height and proves that this extension is inactive on the component. The exit argument determines a unique pole. The proof constructs a global diffeomorphism, identifies the solution with the radial profile and proves the metric identities on all smooth angular curves. [RigidityMetric](DGVolume/RigidityMetric.lean) realizes arbitrary sphere tangents by such curves. This is the polar-coordinate description of hyperbolic space. Conversely, [ModelEquality](DGVolume/ModelEquality.lean) gives the two equality statements from the radial representation, a global diffeomorphism whose radial coordinate is the distance, and the unit speeds of its rays. The proof uses neither gradient equality nor a description of the regular set as an input.
5. [FactorComparison](DGVolume/FactorComparison.lean) constructs the inverse and identifies the intrinsic curvature entries. Its type still quantifies over a weak equation in adapted coordinates. [VolumeIdentification](DGVolume/VolumeIdentification.lean) computes the restriction of the global measure to a chart on a $\sigma$-compact manifold. [VolumeAgreement](DGVolume/VolumeAgreement.lean) proves equality with Tau Ceti’s Riemannian measure by the Gram determinant and Haar measure transformation laws, then derives the standard weak chart formula. [VolumeConsequences](DGVolume/VolumeConsequences.lean) derives the local weak second derivatives from this same volume. An adapted chart further requires the change of coordinates for the flux and the test functions. The conformal metric also needs a global comparison of curve lengths and a curvature identification at the model level.

Inspect the complete input structures and the printed theorem types in the [continuation](DGVolume/CheckContinuation.txt), [rigidity](DGVolume/CheckRigidity.txt) and [source](DGVolume/CheckSource.txt) reports. In particular, `comparison_from_local` and `proposition_4_7` have different starting points. Only the latter is counted as a completed statement of the paper here.

### Strict comparison at a common height

For $k>K$ start with a finite branch having initial value far above both maximal heights. Its speed exceeds that of the positive $K$-profile at all common heights. [ShootingGap](DGVolume/ShootingGap.lean) controls the minimum difference as the initial value moves. [PhaseContact](DGVolume/PhaseContact.lean) differentiates the difference of the $p$th powers of the speeds with respect to height. The two source terms cancel. An interior contact would force equal values of $S'/S$, and the second derivative then contradicts $k^2>K^2$. [EqualPole](DGVolume/EqualPole.lean) rules out equal initial heights using the inverse radii and the radial Wronskian. [LimitProfiles](DGVolume/LimitProfiles.lean) passes to the maximal positive branch. For the second conclusion of Corollary 4.2, [PowerRescale](DGVolume/PowerRescale.lean) also transports maximality under scaling.

At fixed curvature [RadialEnvelope](DGVolume/RadialEnvelope.lean) approaches $K$ from above. Strict comparison bounds the initial heights from below and upper semicontinuity gives the matching upper bound. [MatchedRadius](DGVolume/MatchedRadius.lean) proves the distance estimate along a ray. Equality at a positive radius forces the two mean curvatures, hence the two radii, to agree. The difference of fluxes in [RadialContact](DGVolume/RadialContact.lean) then forces equal initial values. At radius zero the argument uses positivity of the speed away from the pole. The [audit](DGVolume/CheckEnvelope.txt) shows the quantifiers over entire radial solutions.


### Initial-height variation and the full interval of speeds

Let $R$ be a finite first zero. On every compact subinterval $[0,T]$ with $T<R$, [PoleBounds](DGVolume/PoleBounds.lean) gives uniform bounds on the initial-height difference quotients. [PoleLinear](DGVolume/PoleLinear.lean) identifies the limit equations and proves their uniqueness. [PoleVariation](DGVolume/PoleVariation.lean) obtains the derivatives of the original solution and flux. The flux variation has the opposite sign to the derivative of $S_K^m Y^{p-1}$ with respect to the initial value.

On $[R/2,R]$ the argument switches to the state

$$
\left(U,\ \frac{p-1}{p}Y^p+\int_0^U f(\max(s,0))\,ds\right).
$$

[BranchEnergy](DGVolume/BranchEnergy.lean) proves the energy derivative also along the continued branch. The speed stays bounded away from zero in [TerminalBounds](DGVolume/TerminalBounds.lean). [EnergyBounds](DGVolume/EnergyBounds.lean) and [TerminalVariation](DGVolume/TerminalVariation.lean) give uniform control of difference quotients up to the endpoint. [ExtendParameter](DGVolume/ExtendParameter.lean) and [InteriorToZero](DGVolume/InteriorToZero.lean) recover the flux variation and identify the two constructions on their common domain. This avoids differentiating $f$ at zero.

[Elasticity](DGVolume/Elasticity.lean) controls the primitive ratio. [GreenShape](DGVolume/GreenShape.lean) gives the monotonicity of the coefficient in Green coordinates. [WronskianModel](DGVolume/WronskianModel.lean) builds the actual profile entering the [Pohozaev calculation](DGVolume/WronskianXi.lean) and [Wronskian sign argument](DGVolume/WronskianSign.lean). Thus $\partial_b U(R)<0$. The formula for the derivative of the first zero in [HeightDerivative](DGVolume/HeightDerivative.lean) and the continuation argument in [HeightInterval](DGVolume/HeightInterval.lean) exclude finite right endpoints of crossing intervals. Finally [HeightSpeed](DGVolume/HeightSpeed.lean) supplies continuity in the central height, including the pole. The speed at zero radius means the negative of the right derivative. The [final statement](DGVolume/AllSlopes.lean) includes the endpoint $s=b_K$.

### The primitive and the dilation gap

[Scale.lean](PLaplaceComparison/Scale.lean) uses $m=p^*$ and $H(s)=f(s)/s^{p-1}$. The structure `Primitive` specifies $J(0)=0$, $J'=f$, continuity, positivity and monotonicity of the source, and $sf(s)\le mJ(s)$. For $0<p<m$ it proves that one uniform strict contraction of $J(s)/s^m$ under dilation is equivalent to a growth bound

$$
\frac{H(t)}{H(s)}\le A(t/s)^\beta,\qquad t\ge s>0,\quad 0<\beta<m-p .
$$

If the gap fails, the proof constructs a positive sequence $b_j$ with $f(b_j t)/f(b_j)\to t^{m-1}$ locally uniformly on the **open** positive half-line. [CriticalProfile](DGVolume/CriticalProfile.lean) differentiates the critical radial flux. [CriterionTests](DGVolume/CriterionTests.lean) uses the convergence of the normalized solutions on compact intervals and restores the original scale. [Criterion](DGVolume/Criterion.lean) constructs a positive radial weak solution on a ball where the logarithmic estimate fails away from the pole and the potential estimate fails at the pole for the very same constant. Its proof constructs the extension of the source to zero and preserves the original primitive. See [the Lean declarations](DGVolume/CheckEstimates.txt).

### The three identities at a regular point

[LocalData](PLaplaceComparison/NormalData.lean) uses a scalar $v$ of class $C^3$ and a metric matrix $G$ with inverse $g$, both of class $C^2$ near the point. The axes are normal and adapted to $dv$. Write $v_0=c>0$ and $v_i=0$ in the other directions. Index $0$ corresponds to `none` in Lean. [RiemannianFrame](DGVolume/RiemannianFrame.lean) now constructs this data directly from the manifold. The [coordinate construction](DGVolume/NormalCoordinates.lean) gives $G(x)=I$ and $dG(x)=0$ at the center, with $Gg=I$ throughout a neighborhood. The hypotheses and conclusions are displayed in the [Lean report](DGVolume/CheckBochner.txt). [NormalInverse.lean](PLaplaceComparison/NormalInverse.lean) differentiates the product twice, so the signs of the second derivatives of the two matrices are forced. Commutation of ordinary third partials follows from [local differentiability](PLaplaceComparison/NormalDifferential.lean).

Write $H_{ij}=\partial_i\partial_j v$ and $B_{abij}=\partial_a\partial_b g^{ij}$. Along axis $i$ the [squared gradient](PLaplaceComparison/NormalGradient.lean) has derivatives

$$
 w_i=2cH_{0i},\qquad
 w_{ii}=2\sum_jH_{ij}^2+2c\,\partial_i^2\partial_0v+c^2 B_{ii00}.
$$

The [Ricci computation](DGVolume/CoordinateRicci.lean) derives the curvature component from the actual Christoffel symbols of the pullback metric. In the [Christoffel calculation](PLaplaceComparison/NormalRicci.lean) the Ricci component is the contraction $\sum_i(\partial_i\Gamma^i_{00}-\partial_0\Gamma^i_{i0})$. Hence

$$
 \frac12\sum_i B_{ii00}=\operatorname{Ric}_{00}-\sum_i\partial_0\Gamma^0_{ii},\qquad
 \frac12\sum_i w_{ii}=|H|^2+c\,\partial_0\Delta v+c^2\operatorname{Ric}_{00}.
$$

[NormalOperator.lean](PLaplaceComparison/NormalOperator.lean) calculates the divergence of the linearized flux and the derivative of $\Delta_p v$ along the first axis. [RegularPoint.lean](PLaplaceComparison/RegularPoint.lean) identifies the derivatives with those of the original functions. The cases $\ell=1$, $\ell=p/2$ and general $\ell>0$ give the three identities. This is a local calculation in the normal coordinates used in the paper. The existence of a normal chart on an abstract manifold and the interior regularity of weak solutions lie outside this calculation.

### The variational equation in Lemma 2.2

[Dirichlet](PLaplaceComparison/Dirichlet.lean) uses [Tau Ceti’s Lax–Milgram formulation](vendor/TauCeti/Analysis/InnerProductSpace/LaxMilgram.lean). In a real Hilbert space let $M(v)$ and $E(v)$ be nonnegative with $M(v)+E(v)=\|v\|^2$. If the continuous bilinear form satisfies $B(v,v)\ge M(v)+aE(v)$ with $a>0$, the proof constructs a continuous linear solution map $S$. For each continuous linear functional $h$, the unique vector solving $B(u,v)=h(v)$ for every $v$ is $u=Sh$. The proof also gives $\min(1,a)\|Sh-Sk\|\le\|h-k\|$.

The ball construction in [DropSpace](DGVolume/DropSpace.lean) and [DropTests](DGVolume/DropTests.lean) proves the center drop given the normalized Sobolev and weak-gradient data. Their construction on all required Riemannian balls is outstanding.

### Weak identities in a regular chart

Write $D=(\det G)^{1/2}$ and $W(z)=g^{ij}\partial_i z\,\partial_j z$. The input in [WeakChart](PLaplaceComparison/WeakChart.lean) is

$$
\int D\,W(u)^{p/2-1}g^{ij}\partial_j u\,\partial_i\varphi
=\int D\,f(u)\varphi\qquad (\varphi\in C_c^\infty(O)).
$$

[WeakDivergence](PLaplaceComparison/WeakDivergence.lean) uses [Tau Ceti’s directional integration by parts](vendor/TauCeti/Analysis/Calculus/LineDeriv/IntegrationByParts.lean) in each coordinate and applies the fundamental lemma of the calculus of variations. [VolumeDerivative](PLaplaceComparison/VolumeDerivative.lean) differentiates the determinant by multilinearity. [MetricCompatibility](PLaplaceComparison/MetricCompatibility.lean) differentiates the inverse relation. [FluxDivergence](PLaplaceComparison/FluxDivergence.lean) then identifies the weighted flux divergence. The pointwise equation follows on a neighborhood where the gradient is nonzero. Only regularity at the selected point is supplied in the local data.

The statements in [WeakIdentities](PLaplaceComparison/WeakIdentities.lean) use this argument in three ways.

- For Lemma 2.3, $u=e^{-v}$. The [primitive](PLaplaceComparison/CorrectionPrimitive.lean) is an interval integral. [JetDivergence](PLaplaceComparison/JetDivergence.lean) identifies the linearized divergence and [LogCorrection](PLaplaceComparison/LogCorrection.lean) proves the cancellation of the source derivative.
- For Lemma 3.1, $u=U(v)$ with $U'<0$. [ProfilePullback](PLaplaceComparison/ProfilePullback.lean) derives $\Delta_pv=h\,w^{p/2}+B(1-w^{p/2})$. [MaximumJet](PLaplaceComparison/MaximumJet.lean) supplies differential consequences of a local maximum. The contact theorem uses the local maximum itself and $w=1$.
- For Lemma 3.2, [RadialRate](PLaplaceComparison/RadialRate.lean) derives the Riccati identity from the radial flux equation. [ContactBand](PLaplaceComparison/ContactBand.lean) controls the error on $1/2\le w\le3/2$. The constant is chosen before the coordinate data, the profile and the source.

The formalization uses coordinate functions on a finite-dimensional real normed space and a Haar measure. Going from the geometric hypotheses to these charts, including interior regularity, is a separate task. No test across the critical set is justified by the above calculation.

### The integral estimate for a positive solution

[Picone](PLaplaceComparison/Picone.lean) handles the estimate of Lemma 2.5 in a finite-dimensional real coordinate space. The gradient at $x$ is the image of the Fréchet derivative under a continuous field of linear maps. The measure is locally finite and absolutely continuous with respect to a Haar measure. The input `Picone.Weak` is the weak equation tested against all compactly supported locally Lipschitz functions, including finiteness of the two integrals.

For a nonnegative compactly supported Lipschitz function $\eta$, [PiconeTest](PLaplaceComparison/PiconeTest.lean) constructs $\eta^p u^{1-p}$, proves support and local Lipschitz properties, and differentiates the product at differentiability points of $\eta$. Rademacher's theorem supplies these points almost everywhere. [PiconeEnergy](PLaplaceComparison/PiconeEnergy.lean) proves measurability and integrability of the gradient energy. [PiconeYoung](PLaplaceComparison/PiconeYoung.lean) proves the pointwise estimate, including the case of zero gradient when $1<p<2$. Integration yields

$$
\int\frac{f(u)}{u^{p-1}}\eta^p\,d\mu \le \int |\nabla\eta|^p\,d\mu .
$$

The preceding Euclidean computation is one way to organize the local inequality. For the full manifold statement, [lemma_2_5_smooth](DGVolume/SmoothResults.lean) combines an intrinsic proof with the [extension from smooth tests](DGVolume/ExtendTests.lean). That extension treats the Riemannian volume of the same metric as the equation.

### Weak comparison on a ball

[The signed polar formula and the test calculation](DGVolume/CheckBall.txt) apply on a ball with the local Ricci bound. For the continuous nonnegative radial minorant, the comparison function is the double integral in the manuscript. The positive excess is squared and extended by zero. A strict inequality on the boundary permits this test. Scaling the barrier by a factor strictly between zero and one forces the excess at the center to vanish. The proof then passes to the sphere minimum and lets the factor tend to one. [ContactBall](DGVolume/ContactBall.lean) applies this argument to the hypothesis called `Segment.BallComparison` in the radial contact argument.

### From the pole to a regular contact

In [Contact.lean](PLaplaceComparison/Contact.lean), the ball inequality and the radial primitive identity first force the endpoint value $v(\gamma(R))=R$. The two one-Lipschitz inequalities then give $v(\gamma(t))=t$ along the segment. Equality of derivatives at an interior time follows by equality on a neighborhood. The variable `G` is a scalar gradient norm satisfying the two indicated directional inequalities. The proof never differentiates $U^{-1}$ at the pole.

[Flux.lean](PLaplaceComparison/Flux.lean) takes $m=n-1$ as a natural number, $S=\sinh(Kr)/K$ and $C=\cosh(Kr)$. The primitives $V,Z$ vanish at zero and have derivatives $S^m$ and $S^m g$ with $g=f\circ U$. The last bound is written $(m+1)C/S$, equal to $nK/\tanh(Kr)$.

### The radial initial value problem

[Problem.ofData](PLaplaceComparison/Problem.lean) takes the initial height, the curvature parameter and the source. To solve the singular initial value problem, put $m=n-1$ and $g(x)=f(\min(b,\max(0,x)))$. The [integral operator](PLaplaceComparison/TrialOperator.lean) is

$$
T(V)(t)=b-\int_0^t\left(S(s)^{-m}\int_0^s S(x)^m g(V(x))\,dx\right)^{1/(p-1)}ds.
$$

For a delay $\delta>0$ the iterates defining $V_\delta(t)=T(V_\delta)((t-\delta)_+)$ [stabilize](PLaplaceComparison/Delay.lean) on each compact interval. The [velocity estimate](PLaplaceComparison/TrialSpeed.lean) bounds the speed by $(t f(b))^{1/(p-1)}$. On $[0,R]$ this controls both the modulus of continuity and the error in the undelayed equation. [Volterra.lean](PLaplaceComparison/Volterra.lean) obtains a fixed point by compact convergence. The two integrals pass to the limit by dominated convergence.

The structure `SignedBranch` records $U,D$ with $U(0)>0$, $D(0)=0$, $U'=D$ and

$$
\left(S^{n-1}|D|^{p-2}(-D)\right)'=S^{n-1}f(U)
$$

as long as the solution remains positive. The two functions are continuous on $[0,\infty)$, and their values after a first zero play no role. The sign of $D$ follows from strict increase of the flux. The [signed equation](PLaplaceComparison/Signed.lean) thus gives the [initial branch](PLaplaceComparison/FirstZero.lean) with $Y=|D|$. The structure `Radial` requires positivity at every radius. It is used for results about an entire positive profile, including Lemma 4.11. The first-zero theorem uses the weaker branch data.

With the same weight and source, two profiles on a common positive interval satisfy a useful estimate. Suppose $Y,Z\le B$ and the logarithm of the source has Lipschitz constant $(p-1)L$ over the relevant heights. The [speed comparison](PLaplaceComparison/Dependence.lean) gives $Y-Z\le dY$ if the ratio of the two source values up to that radius is bounded by $e^{(p-1)d}$. Applying this comparison in both directions at a maximum of $e^{-BLt}|U(t)-V(t)|$ yields

$$
|U(t)-V(t)|\le e^{BLt}|U(0)-V(0)|.
$$

The [uniqueness proof](PLaplaceComparison/Uniqueness.lean) obtains the required source inequalities from positivity and Lipschitz continuity on compact intervals of positive heights. Equality of the initial values forces equality of both the heights and the speeds.

[InitialValue.lean](PLaplaceComparison/InitialValue.lean) combines the construction, uniqueness and endpoint alternatives. When the parameters converge, monotonicity of the sources lets the proof use pointwise convergence at each positive height. [Stability.lean](PLaplaceComparison/Stability.lean) gives convergence of the first zeros and of the speeds at the inverse levels, including zero. It also gives uniform convergence on the fixed interval $[0,1]$ after dividing the height by its initial value.

For $S(r)=r$ the [Euclidean estimates](PLaplaceComparison/Euclidean.lean) imply $p<n$ for any entire branch. In this range the critical source conclusion and the [growth condition](PLaplaceComparison/Subcritical.lean) are incompatible. [Lemma 3.4](PLaplaceComparison/EuclideanCrossing.lean) thus gives a finite first zero at every positive initial height. For [Lemma 3.5](PLaplaceComparison/Shooting.lean), let $\mu=H(b)^{1/p}$. The [rescaled profiles](PLaplaceComparison/Rescale.lean) have initial height one and sources $f(bs)/f(b)$. The [compactness](PLaplaceComparison/CompactSource.lean) and [inheritance](PLaplaceComparison/Inheritance.lean) arguments give a limiting Euclidean problem. Its transverse first zero persists under perturbation. Undoing the rescaling multiplies its speed by $b\mu$, which tends to infinity.

### The largest central height

The [spectral barrier](PLaplaceComparison/SpectralEndpoint.lean) gives a nonempty interval of admissible heights even at the repeated characteristic root. The first-zero stability result makes finite crossing an open condition. To obtain a largest admissible height and upper semicontinuity, [Lemma 4.2](PLaplaceComparison/MaximalProfile.lean) also needs a uniform upper bound as the curvature parameter varies over a compact interval.

The first growth case follows from Lemma 3.5. In the remaining two cases [HeightCases.lean](PLaplaceComparison/HeightCases.lean) gives a direct radial proof. Write $Y=-U'$. For $p>n$ one has $(SY)'\ge(1-(n-1)/(p-1))Y$. When $p=n$ and $f'/f\to\alpha>0$, take $c<1/\alpha$ sufficiently close to $1/\alpha$ and $p/\alpha<B<p^2c/(p-1)$. The [slope bound](PLaplaceComparison/CriticalSlope.lean) gives $SY\le B$ near the pole. At large heights one has $cf\le J\le Df$, where $J'=f$. The [radial Pohozaev inequality](PLaplaceComparison/CriticalPohozaev.lean) gives

$$
pcY^{p-1}\le \frac{p-1}{p}SY\,Y^{p-1}+SJ(U).
$$

Consequently $Sf(U)\ge\delta Y^{p-1}$ for some $\delta>0$. The estimate $(SY)'\ge\delta Y/(p-1)$ bounds the height drop until the profile falls below the chosen large height or reaches a fixed small radius. [FixedRadius.lean](PLaplaceComparison/FixedRadius.lean) controls the values at that radius. This argument applies to entire radial profiles. The full ball estimates of Proposition 3.11 remain open.

### The phase and its endpoint

For $S(r)=\sinh(Kr)/K$ the [phase calculation](PLaplaceComparison/Phase.lean) uses the inverse of the strictly decreasing profile and obtains the one-sided derivative at $b=U(0)$. The [sharpness proof](PLaplaceComparison/SharpRadial.lean) derives

$$
\lim_{r\downarrow0}\frac{|U'(r)|^p}{\int_{U(r)}^{U(0)}f(s)\,ds}
=\frac{p}{n(p-1)} .
$$

Every smaller coefficient fails at all sufficiently small positive radii. This proves optimality within each such profile. The comparison with an arbitrary manifold solution remains open in this development.

### The threshold for the logarithmic slope

The structure `Peak.Profile` in [Peak.lean](PLaplaceComparison/Peak.lean) uses $a=p-1$, $D=(n-1)d$, $M=(n-1)K$ and $z=-U'/U$. The input includes the Riccati equation, the limit $M/a$, strict monotonicity of the phase ratio, and signs of the quadratic expression at local extrema. Below and at $D=2a$, Lean proves a strict pointwise upper bound and a least upper bound. Above it, under the power and hyperbolic identities, Lean proves that a unique positive global maximizing radius exists and that the maximum exceeds $M/a$.

For (1.30), `normalizedPeakLimit` takes the quadratic error bound and $E/(d-d_c)\to0$ as hypotheses. The proof derives the limit of $(C_d-L)/((d-d_c)E)$ with $E=e^{-2Kr_d}$. It does not estimate $r_d$.

### An alternative critical-growth argument

[Critical.lean](PLaplaceComparison/Critical.lean) replaces the limiting phase analysis in Lemma 4.11 with a bounded-growth contradiction. In the next two displays, $t=\log r$, $\alpha=(n-p)/p$, $m=p^*$, $E=r^{n-p}V^p$, $A=r^nJ(V)$, $B=r^nV f(V)$ and $Z=(r|V'|/V)^{p-1}$. [Pohozaev.lean](PLaplaceComparison/Pohozaev.lean) differentiates the radial expressions. [RadialCritical.lean](PLaplaceComparison/RadialCritical.lean) changes to logarithmic time and proves the balances

$$
P'=\alpha(mA-B),\qquad EZ'=pP+B-pA .
$$

The [radial estimates](PLaplaceComparison/RadialBounds.lean) and the sign of $P'$ give $0<E\le D$, $0\le P\le CE$ and $Z\le L$. Positivity and the critical growth hypothesis give $A\ge0$ and $B\le mA$. If $P(t_0)=P_0>0$, then $P$ is nondecreasing. For $t\ge t_0$ the function $W=\alpha P_0Z+CP$ satisfies

$$
EW'=\alpha P_0\big(pP+(m-p)A\big)+(CE-P_0)P'
\ge \alpha pP_0^2 .
$$

The mean value theorem contradicts the upper bound on $W$. Thus $P=0$. Given the radial range and continuity, the source must satisfy $sf(s)=mJ(s)$ throughout $(0,b]$. Differentiating $J(s)/s^m$ and applying the mean value theorem now identifies $f(s)=cs^{m-1}$. This argument stops before the classification of the underlying manifold.

### Where the critical classification enters Theorem 1.5

[Manuscript](PLaplaceComparison/Manuscript.lean) `lemma_4_11_positive` uses
[positive_extension](PLaplaceComparison/PositiveSource.lean) to choose the right limit of the monotone source at zero without changing its integrals. Given the entire positive radial solution in Lemma 4.11, this proves the power law on its range. A second approach in [CriticalPlateau](DGVolume/CriticalPlateau.lean), [CriticalApproximation](DGVolume/CriticalApproximation.lean) and [CriticalReduction](DGVolume/CriticalReduction.lean) caps the source above the supremum, approximates the cap by differentiable functions, and uses the expanding comparison with local data. It obtains the power identity before any classification is invoked.

For $q=np/(n-p)$ and $t=c^{1/(q-p)}$, the two identities underlying the reduction are
$$
|\nabla(tu)|^{p-2}\nabla(tu)=t^{p-1}|\nabla u|^{p-2}\nabla u,
\qquad (tu)^{q-1}=t^{p-1}cu^{q-1}.
$$
[CriticalScaling](PLaplaceComparison/CriticalScaling.lean) proves homogeneity of the coordinate flux, scaling of a supremum and the normalized weak equation for smooth compactly supported tests on a chart. The calculation includes critical points. [GlobalWeak](PLaplaceComparison/GlobalWeak.lean) proves the corresponding scaling on the manifold with `Intrinsic.Weak`. For a nonempty compact manifold the constant test gives $\int f(u)=0$, contradicting positivity. Given the power law up to the supremum, `Intrinsic.critical_normalization` proves noncompactness, positivity and $C^1$ regularity of the rescaled solution, boundedness, the exact supremum and the normalized weak equation.

[VolumeConsequences](DGVolume/VolumeConsequences.lean) first extends the weak identity to the intrinsic tests by `intrinsic_of_smooth`. The statement `critical_on_manifold` then starts with the smooth test identity for the original metric and the local data of the comparison proof. Its conclusions include both the source power law and the normalized equation, as well as noncompactness. The Euclidean classification does not occur in its hypotheses.

In the paper the next step invokes the [classification by He, Sun and Wang](https://arxiv.org/abs/2612.13249). The bounded positive solution case on a complete noncompact manifold with nonnegative Ricci curvature would suffice. This project has no Lean proof of that classification and does not introduce it as an axiom.

Separately, [CriticalBubble](PLaplaceComparison/CriticalBubble.lean) defines the explicit real profile, checks the coefficient after scaling, and derives its radial derivative, including the value at the center. The theorem `criticalF` eliminates the radius to give the identity for the absolute derivative of that profile. Identifying the original solution with that profile via an isometry remains open.

### The Green transform in Proposition 5.1

In [WeakTransform](PLaplaceComparison/WeakTransform.lean) take a function $T$ with $T'>0$ and $a=(T')^{p-1}$ of class $C^1$ on an open interval containing the heights on the test support. Lean checks that $a(u)\varphi$ is admissible. The term $a'(u)|\nabla u|^p\varphi$ is integrable by continuity on the compact support. Subtracting it from both pairings gives
$$
\int_M |\nabla T(u)|^{p-2}\langle\nabla T(u),\nabla\varphi\rangle
=\int_M \big(a(u)f(u)-a'(u)|\nabla u|^p\big)\varphi .
$$
The calculation does not divide by $|\nabla u|$. In [IntrinsicGreen](PLaplaceComparison/IntrinsicGreen.lean) one takes $T=G\circ U^{-1}$. The radial equation gives $a'=af/F^p$. The formula holds for all compactly supported $C^1$ tests in the region $0<u<U(0)$. The source is nonnegative at a point if and only if $|\nabla u|\le F(u)$ there. The sign is thus tied to Theorem 1.3.

The normalized improper integral and the polar calculation are in [GreenFlux](PLaplaceComparison/GreenFlux.lean). For a test with common value $\varphi_0$ at the pole and zero value at the outer sphere, the integral of the pairing is $\sigma(\Theta)\varphi_0$. To conclude the assertion about a Dirac mass for the original solution requires the rigidity theorem and transport of this integral to the given metric.

### Curvature and the role of realizability

[Conformal.lean](PLaplaceComparison/Conformal.lean) begins with the scalar contraction of the geometric change formula and the trace identity. It derives the defect comparison and its equality conditions. For $p>2$ the fixed-height problem reduces to minimizing

$$
a(y^{1-p/2}-y)-b(1-y),\qquad 0<y\le1.
$$

Lean checks the minimizer, the threshold $pa\ge 2b$, and the conditional sharpness statements. The hypothesis `realize` in the last two comparison theorems asks for all slopes at zero curvature excess. Establishing it on hyperbolic space requires Lemma 5.2. The completeness proof is expressed for two metric spaces using the primitive length inequality and a short-distance comparison.

[SphereEndpoint](PLaplaceComparison/SphereEndpoint.lean) gives a further scalar calculation. For $1<p<2$ and $a,b>0$ the infimum is $-b$ and is never attained. At $p=2$ it is $\min(0,a-b)$. If $a=b$ the defect vanishes for every slope. The geometric sharpness of these bounds still requires the realization argument.

### From the weak equation to a spectral obstruction

[Intrinsic.Test](PLaplaceComparison/Intrinsic.lean) requires compact support in the domain and local Lipschitz continuity after composition with each $C^1$ parametrization. The extension theorem derives integrability and equality of both pairings for this class from the smooth weak equation. The manuscript uses $\eta^p u^{1-p}$ as an admissible test in Lemma 2.5. Lean proves its admissibility for this test class using positivity and the local $C^1$ regularity of $u$. It uses Rademacher's theorem and differentiates the product almost everywhere. The proof of [SmoothWeakOn.extend](DGVolume/ExtendTests.lean) uses finite localization, mollification on compactly contained patches and dominated convergence. The integrability of the source on each compact set follows by testing with a smooth cutoff equal to one on a neighborhood of the set.

[MeasurableApprox](PLaplaceComparison/MeasurableApprox.lean) and [GradientEnergy](PLaplaceComparison/GradientEnergy.lean) compare the norm in a varying metric with locally fixed norms, then use a countable cover. The resulting measurability and the [gradient bound for Lipschitz functions](PLaplaceComparison/GradientBound.lean) imply that $\int |\nabla\eta|^p$ is finite. The real integral inequality in `Intrinsic.lemma_2_5` has no separate finite energy premise.

Writing $r=d(o,\cdot)$, exponential cutoffs and convergence of the weighted integrals give
$$
\inf_{s>0} f(s)/s^{p-1}\le (D/p)^p
$$
when the ball volumes grow at most as $C_b e^{bR}$ for each $b>D$. The Euclidean result includes $D=0$. In [PolarVolume](PLaplaceComparison/PolarVolume.lean), `PolarFormula` specifies a disintegration of the ball volume up to cut time. Along each ray the input includes $A'=-A^2-Q$, symmetry of $A$, $\operatorname{tr} Q\ge -mK^2$, the density equation $J'=(\operatorname{tr} A)J$ and $J(t)/t^m\to1$ at the pole. [PolarComparison](PLaplaceComparison/PolarComparison.lean) proves that $J/S_K^m$ is nonincreasing, including $K=0$. Integration gives the volume bound and hence $D=mK$. [PolarIntegral](DGVolume/PolarIntegral.lean) proves a signed polar integration formula on balls and [PolarRatio](DGVolume/PolarRatio.lean) handles the density of the exponential map. The [intrinsic proof of Proposition 4.1](DGVolume/SpectralRicci.lean) instead uses the upstream Bishop–Gromov bound for the same volume measure as in the weak equation. The hypotheses of this proof contain no polar decomposition or volume estimate. See [the Lean declarations](DGVolume/CheckObstruction.txt).

## Interpreting the audit

`lake build` elaborates and checks the proof files. `lake env lean Audit.lean` rejects local axioms and follows dependencies of theorems, definitions and opaque declarations, including private proofs and generated theorem declarations. Its internal counts can exceed the number of named public results. The audit accepts only `propext`, `Classical.choice` and `Quot.sound`. In combined mode the audit checks both generated modules containing the same proofs. A successful audit does not remove hypotheses or verify the translation from the manuscript. To review that translation, compare the output of `lake env lean paper/Numbered.lean` with the PDF and the input structures above.
