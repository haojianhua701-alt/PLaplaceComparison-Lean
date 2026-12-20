# Geometric analysis of the p-Laplace equation

This directory builds on the [Lean companion](../README.md). The [proof guide](../VERIFICATION.md) describes the status of each numbered statement. The formalization is incomplete.

## What the proofs use

The [upstream project](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) and the p-Laplace companion use Lean 4.36.0 and the same Mathlib revision. This checkout contains the 992 source modules reached from [BishopGromov](DifferentialGeometry/Geometry/Comparison/Volume/BishopGromov.lean). See the [license](LICENSE), [notice](NOTICE), [checksums](files.sha256), [build log](geometry-build.txt) and [upstream theorem check](checked-volume.txt). The Lake job count includes dependencies. It is unrelated to the number of statements in the manuscript.

### The metric and volume

[MetricVolume](MetricVolume.lean) constructs a smooth tensor from the Riemannian bundle metric and identifies the metric balls. [VolumeAbsolute](VolumeAbsolute.lean) proves the absolute continuity needed to apply the almost everywhere differentiability results for Lipschitz functions. The metric volume of DifferentialGeometry is used in the weak equation, energy and volume estimates. A change between two integrals never follows from absolute continuity alone.

[ModelTransfer](ModelTransfer.lean) sends the curvature parameter $-K^2$ to the paper's $K$ and proves
$$
 V_{-K^2,m+1}(R)=(m+1)\omega_{m+1}\int_0^R S_K(t)^m\,dt.
$$
The proof bounds a closed ball by open balls of all larger radii and uses continuity of the right side. It needs no assumption about the measure of spheres. [SpectralRicci](SpectralRicci.lean) derives volume growth from the Ricci bound and applies [the integral estimates](VolumeSpectral.lean). The resulting spectral bound takes no volume growth or polar formula as a hypothesis.

### Regular-point geometry

[RiemannianBochner](RiemannianBochner.lean) proves the three formulas in Lemma 2.1 for a scalar of class $C^3$ at a regular point on a smooth Riemannian manifold. [ChartMetric](ChartMetric.lean), [ChartScalar](ChartScalar.lean) and [ChartInner](ChartInner.lean) compute the coordinate form of the metric, the scalar and their first-order pairings. [NormalCoordinates](NormalCoordinates.lean) constructs the change of variables. It uses the adapted basis, a quadratic correction that cancels the first derivatives of the metric, the inverse function theorem and the local inverse metric. [RiemannianFrame](RiemannianFrame.lean) identifies the resulting first component with the length of the Riemannian gradient. [CoordinateRicci](CoordinateRicci.lean) computes the Ricci term by differentiating the Christoffel symbols of this metric.

The identity uses the usual coordinate definition of the curvature. To use the separate curvature bound in the comparison library one still needs to relate that definition to the curvature tensor used there. A regularity argument upgrading a $C^1$ weak solution on its regular set is also required for the PDE applications.

[NormalExtension](NormalExtension.lean) realizes the basis by commuting smooth fields in a neighborhood. Metric compatibility and the torsion identity determine the connection coefficients. Differentiating their scalar pairings gives the curvature contraction at the center. The final trace is taken in the constructed orthonormal basis. The proof also identifies the weak flux pairing and the gradient length in the chart.

[ContactMinimum](ContactMinimum.lean) proves a strong minimum principle using a Gaussian barrier on a closed Euclidean ball. Its input is a pointwise second derivative inequality with a uniform lower ellipticity bound and a trace bound. It yields propagation on a connected domain given such inequalities locally. To apply this to Lemma 4.6 one still has to derive those inequalities in fixed charts for the inverse profile.

### Weak formulation

For $u$ of class $C^1$, [SmoothWeakOn](SmoothWeak.lean) asks for integrability and equality of the two pairings for every compactly supported smooth test. [SmoothResults](SmoothResults.lean) states Lemmas 2.5 and 2.6, the nonexistence conclusion of Proposition 3.6, Proposition 4.1 and the annular comparison with this definition.

[LocalizeTests](LocalizeTests.lean) decomposes a locally Lipschitz test into chart tests. [ChartPatch](ChartPatch.lean) controls the supports in a common compact subset of the domain. [Mollify](Mollify.lean) gives the Euclidean approximation and convergence of directional derivatives outside one null set. [ChartLimit](ChartLimit.lean) pulls the exceptional set back to the manifold. In [SmoothWeak](SmoothWeak.lean) a smooth cutoff equal to one near the compact set gives local integrability of the source directly from the equation. Dominated convergence then passes both sides of the equation to the limit. [ExtendTests](ExtendTests.lean) combines these arguments.

For the Euclidean counterexamples in [EuclideanObstruction](EuclideanObstruction.lean) the tests can be any $C^1$ functions supported inside the ball. The proof constructs classical radial profiles, differentiates the radial function at its center in [EuclideanRegular](EuclideanRegular.lean) and integrates the flux on the rays in [RadialWeak](RadialWeak.lean). Both integrands vanish outside the test support. [ManifoldObstruction](ManifoldObstruction.lean) excludes a positive entire solution for the exponential using the weighted test in [ExponentialPair](ExponentialPair.lean) and the limit in [WeightedObstruction](WeightedObstruction.lean).

[RegularFlux](RegularFlux.lean) proves local strong monotonicity and Lipschitz control of the actual flux off the critical set. [RegularWeak](RegularWeak.lean) transfers smooth tests to an ordinary chart, including the volume density and inverse metric. [RegularDifference](RegularDifference.lean) subtracts the translated equations with compactly supported Lipschitz tests. It then bounds the $L^2$ norm of the difference quotients of the coordinate gradient. [RegularSecond](RegularSecond.lean) uses the Tau Ceti difference quotient criterion to construct all directional weak second derivatives on one ball. The bound holds uniformly in pairs of unit directions. These steps do not establish the required third derivatives.

[DropSpace](DropSpace.lean), [DropEnergy](DropEnergy.lean) and [DropTests](DropTests.lean) derive a uniform center bound in an abstract Sobolev space, including the test by a power and the positive mass estimate. The definitions printed in the [audit](CheckLocal.txt) specify the analytic assumptions. In particular the proof needs a scale invariant Sobolev estimate. The construction from a Riemannian metric and local curvature bound remains open.

### Ball and annulus comparison

[PolarIntegral](PolarIntegral.lean) disintegrates the integral of a signed function on a metric ball into radial integrals up to the cut time. [PolarRatio](PolarRatio.lean) proves the monotonicity and the limit at the pole of the polar density divided by $S_K^{n-1}$, including $K=0$. [WeakRay](WeakRay.lean) uses the second mean value theorem to integrate against this monotone quotient. The proof allows a jump to zero at the cut time.

[RayComparison](RayComparison.lean) bounds the directional derivative of a $C^1$ function on a geodesic. [PolarExcess](PolarExcess.lean) integrates the result using the local Ricci bound. [ExcessTest](ExcessTest.lean) constructs a test from the square of the positive part of $b-\delta J(r)-u$, extended by zero. The strict boundary inequality places the support inside the open ball. [StrictBall](StrictBall.lean) uses the strict factor $0<\delta<1$ and positivity of the actual source to force the excess to vanish at the center. Finally one takes the boundary minimum and lets $\delta$ tend to one.

[BallComparison](BallComparison.lean) obtains the paper's double integral from this argument for a strictly positive source. [AnnulusRay](AnnulusRay.lean), [AnnulusTest](AnnulusTest.lean) and [AnnulusComparison](AnnulusComparison.lean) give the annular bound used after Proposition 3.8. [StrictBarrier](StrictBarrier.lean) treats strict comparison as curvature varies and passage to the limit. [ContactBall](ContactBall.lean) supplies the geometric ball estimate to the radial contact argument. Its last theorem still uses the range and two-point statements from earlier in Section 4.

[ZeroSourceBall](ZeroSourceBall.lean) removes the strict source positivity condition in the earlier comparison. The weak minimum principle applies on every smaller ball. [FirstSource](FirstSource.lean) uses the first radius at which the prescribed level is reached. Before that radius the minorant vanishes, hence so does the iterated integral at that radius.

### Counterexamples and point selection

[CriticalProfile](CriticalProfile.lean) verifies the equation for the unit critical profile, including the flux derivative. [CriterionSource](CriterionSource.lean) extends a source to zero and preserves its primitive. [CriterionTests](CriterionTests.lean) obtains positive solutions on large normalized balls by convergence of the radial profiles. [Criterion](Criterion.lean) returns a positive C¹ radial weak solution violating the logarithmic bound at an interior point and the source estimate at its center. The same solution violates both bounds. This proves the necessity of the dilation gap in Theorem 1.2.

[Selection](Selection.lean) and [SelectionLimit](SelectionLimit.lean) treat weighted maxima, the alternative for the rescaled radius and height control. [SelectionSource](SelectionSource.lean) allows the sources and thresholds to vary. [SelectionWeak](SelectionWeak.lean) checks the scaled integral equality and the domain at the chosen maximum. The proof still needs to exclude the bounded-scale alternative for the PDE and to identify the rescaled curvature and gradient bounds. Lemma 3.9 remains open.

### Radial comparison

The strict comparison in [Corollary 4.2](StrictCurvature.lean) follows by moving the initial value of a finite branch, ruling out contact at an interior level and at the pole, and passing to the limiting positive solution. [RadialSharp](RadialSharp.lean) passes to equal curvature and treats the equality case using the flux. [RadialConstants](RadialConstants.lean) takes the best constant over all entire positive radial profiles. These last two results concern the radial class.

[RangedProfiles](RangedProfiles.lean) proves the two large-height conclusions for finite radial branches including the flat parameter. [SuperBall](SuperBall.lean) proves the height estimate for arbitrary weak solutions on a ball when the exponent exceeds the dimension. The critical case on manifold balls is still open.

[AllSlopes](AllSlopes.lean) proves the shooting interval and realizes every intermediate speed. The proof uses a first variation near the pole and a change to height and energy near a finite first zero. [RadialExtrema](RadialExtrema.lean) applies this result to scalar optimization at a prescribed height. [GlobalSuper](GlobalSuper.lean) proves finiteness of the supremum above the dimension for arbitrary complete manifolds.

### Conformal change

[ConformalConnection](ConformalConnection.lean) and [ConformalCurvature](ConformalCurvature.lean) compute the transformed connection, Ricci diagonal and scalar curvature. [ConformalNormal](ConformalNormal.lean) passes to the normal component. [ConformalFactors](ConformalFactors.lean) and [ConformalComparison](ConformalComparison.lean) prove the scalar comparisons for the chosen factors. The pointwise estimates distinguish the derivative bounds on the comparison profile from the missing sharp gradient estimate on general solutions.

### From Riemannian volume to the critical equation

[VolumeIdentification](VolumeIdentification.lean) proves the restriction formula on a chart. [VolumeAgreement](VolumeAgreement.lean) identifies the two volume measures by changing bases in both the Gram determinant and the Haar measure. [VolumeConsequences](VolumeConsequences.lean) transfers the weak identity, proves the weak derivative assertion for the original volume, and applies [CriticalReduction](CriticalReduction.lean) before the external classification. [SmallDensity](SmallDensity.lean) and [SmallOscillation](SmallOscillation.lean) treat the two branches of Proposition 2.7 under local analytic hypotheses.

### Local estimates, comparison and equality

[LocalSource](LocalSource.lean) proves the center estimate from uniform local data. [SourceBounds](SourceBounds.lean) gives the covering argument, Liouville conclusion and boundedness from the source. [ContinuationSharp](ContinuationSharp.lean) passes from moving barriers to the sharp estimate. [SharpManifold](SharpManifold.lean) combines the comparison with contact propagation in the slope-controlled and superdimensional branches. These results still require local data. Their full types are printed below.

[PoleStatement](PoleStatement.lean) starts with the system in (4.3) of the paper. [RigidityRadial](RigidityRadial.lean) and [RigidityMetric](RigidityMetric.lean) recover the pole, the global radial coordinates and the metric. [FactorComparison](FactorComparison.lean) identifies the inverse-profile chart and frames at regular points. The normal curvature calculation needs the weak equation in these coordinates.

### Saved Lean reports

* [Regularity steps, barrier arguments, contact and conformal calculations](CheckLocal.txt)

* [Obstructions and Picone inequality](CheckObstruction.txt)
* [Ball and annular comparisons](CheckBall.txt)
* [Critical rescaling and selection](CheckEstimates.txt)
* [Extension from smooth test functions](CheckDensity.txt)
* [Bochner identities at a regular point](CheckBochner.txt)
* [Strict comparison and power sources](CheckCurvature.txt)
* [Finite branches and the height estimate on balls](CheckHeights.txt)
* [Radial rigidity, optimal constants and speeds](CheckEnvelope.txt)
* [First variation, shooting interval and radial optimization](CheckSlopes.txt)

* [Moving comparison and logarithmic estimates](CheckContinuation.txt)
* [Contact, metric rigidity and conformal factors](CheckRigidity.txt)
* [Rescaled solutions, center control and sharp comparison](CheckSource.txt)

## Reproduction

Start at the repository root. Use the Lean toolchain from the two lean-toolchain files and Python 3.10 or later. The scripts use the Python standard library.

```sh
lake exe cache get
python scripts/verify.py --combined
cd DGVolume
python verify_volume.py --companion ..
python check_paper.py
```

The geometry build may take hours on a laptop. The first script in this directory checks the complete upstream file inventory, builds its dependency tree, checks all 992 pairs of objects and Lake traces and prints the type and axiom list of the volume comparison theorem. The next script compiles the local modules in dependency order with warnings treated as errors. The Lean audit files fully import the local modules, check their declarations including private lemmas and print selected signatures and transitive axiom lists. The accepted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

For an existing local build, `python check_paper.py --audit-only` reruns the audits without rebuilding the proofs. For a read-only consistency check of the saved reports and source checksums, run `python check_paper.py --reports`. The last option does not run Lean. Neither a declaration count nor an axiom audit checks whether the formal statement faithfully represents the paper.
