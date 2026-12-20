module

import PLaplaceComparison

/-!
# Statement index for the manuscript

Each #check prints the actual type with its inputs. Numbering follows the
41-page PDF. Entries indicate steps inside the named results, not formal
proofs of all the conclusions of those results.
-/

open PLaplace

-- Three radial statements with all ODE hypotheses expanded.
#check Manuscript.lemma_4_8
#check Manuscript.lemma_4_9
#check Manuscript.lemma_4_11
#check Manuscript.lemma_4_11_positive
#print axioms Manuscript.lemma_4_8
#print axioms Manuscript.lemma_4_9
#print axioms Manuscript.lemma_4_11
#print axioms Manuscript.lemma_4_11_positive

-- Lemmas 3.3 through 3.5 and 4.2. Only the data are bundled.
#print Existence.Data
#print Problem
#print Problem.Converges
#print SourceLip
#print Problem.U
#print Problem.Y
#print Problem.speedAt
#print Existence.Subcritical
#print Existence.admissible
#check Manuscript.lemma_3_3
#check Manuscript.lemma_3_4
#check Manuscript.lemma_3_5
#check Manuscript.lemma_4_2
#print axioms Manuscript.lemma_3_3
#print axioms Manuscript.lemma_3_4
#print axioms Manuscript.lemma_3_5
#print axioms Manuscript.lemma_4_2

-- Intermediate steps in the construction.
#check Existence.volterra
#check Existence.Data.solve
#check InitialBranch.unique_to_endpoint
#check Problem.Converges.finite_stability
#check Existence.compact_source
#check Existence.inherit_subcritical
#check Existence.fast_subsequence
#check Hyperbolic.small_height_interval
#check Hyperbolic.critical_pohozaev
#check Hyperbolic.small_slope_bound
#check Hyperbolic.critical_height_bound
#check Hyperbolic.super_height_bound
#check Manuscript.extremal_limits
#print axioms Manuscript.extremal_limits

-- Lemma 2.1. Input data and normal coordinate derivatives.
#print Normal.LocalData
#print Normal.LocalData.W
#print Normal.LocalData.linearFlux
#print Normal.LocalData.Lp
#print Normal.LocalData.pLaplacian
#print Normal.ric00
#check Normal.flux_linearization
#check Normal.adapted_linearization
#check Normal.inverse_part
#check Normal.part_thirdAt
#check Normal.ricci_trace
#check Normal.gradientSq_power
#check Normal.LocalData.lemma_2_1
#print axioms Normal.LocalData.lemma_2_1

-- Theorems 1.1 and 1.2. The nonlinear growth condition and its obstruction.
#check Scale.Primitive
#check Scale.gap_iff_growth
#check Scale.critical_source_locally_uniform

-- Theorem 1.3. The metric and topological parts of the equality argument.
#check Contact.pole_to_regular
#check Contact.propagate

-- Corollary 1.1. Radial flux and strict derivative comparison.
#check Flux.lemma_4_9
#check Flux.radial_derivative_lt
#check Hyperbolic.radial_integral
#check Hyperbolic.phase_integral
#check Hyperbolic.smaller_coefficient_fails
#check Hyperbolic.optimal_integral_coefficient

-- Theorem 1.4. The scalar peak problem and the final asymptotic implication.
#print Peak.Profile
#check Peak.Profile.subcritical
#check Peak.Profile.supercritical
#check Peak.Profile.peakBounds
#check Peak.normalizedPeakLimit

-- Theorem 1.5. A bounded Pohozaev trajectory and the critical power.
#check Critical.pohozaev_vanishes
#check Critical.defect_on_range
#check Critical.critical_power
#check Critical.source_of_bounded_trajectory

-- Lemma 3.3. Display the ODE data as well as the conclusions.
#print SignedBranch
#print InitialBranch
#print Radial
#check SignedBranch.negative
#check SignedBranch.branch
#check SignedBranch.hyperbolic
#check InitialBranch.alternative
#check InitialBranch.speed_difference
#check InitialBranch.height_control
#check InitialBranch.uniqueness
#check Radial.euclidean_decay
#check Hyperbolic.tendsto_zero

-- Auxiliary first-zero results for a given branch.
#check InitialBranch.lemma_3_4
#check SignedBranch.first_zero

-- Proposition 3.6. The last two declarations construct the test profiles.
#check InitialBranch.center_obstruction
#check InitialBranch.exp_log_obstruction
#check Manuscript.radial_necessary
#check Manuscript.radial_exponential_test

-- Lemma 4.2. The small-height barrier for a strict spectral gap.
#check Riccati.equation
#check Riccati.constant_barrier
#check Riccati.small_initial_values

-- Lemmas 4.8 and 4.9, Proposition 4.10.
#print Phase.P
#check Phase.lemma_4_8
#check Hyperbolic.lemma_4_9
#check Phase.speed_asymptotic
#check Phase.pole_ratio
#check Hyperbolic.log_gradient_bound
#check Hyperbolic.eventual_log_gradient_lt
#check Hyperbolic.upper_at_infinity

-- Lemma 4.11. The last type does not require a sign for the derivative.
#check Pohozaev.energy_deriv
#check Pohozaev.quotient_deriv
#check Pohozaev.P_nonneg
#check Pohozaev.uniform_E
#check Radial.euclidean_bounds
#check Radial.euclidean_range
#check Radial.lemma_4_11
#check SignedBranch.critical_source

-- Theorem 1.6. The radial differential inequality and completeness.
#check Conformal.normal_identity
#check Conformal.normal_comparison
#check Conformal.normal_equality
#check Conformal.ricci_transfer
#check Conformal.ricci_transfer_below
#check Conformal.complete_factor_decreases
#check Conformal.radial_zero_iff_affine
#check Conformal.complete_length_metric

-- Theorem 1.7. Optimization and the change at p = 2.
#check Conformal.sphere_threshold
#check Conformal.sphere_minimum
#check Conformal.hemisphere_bound
#check Conformal.hyperbolic_ball_bound
#check Conformal.attained_hemisphere_bound
#check Conformal.attained_ball_unbounded

-- Supporting arguments from Sections 2 through 4.
#check Bochner.power_coefficients
#check Bochner.correction_cancellation
#check Bochner.trace_bound
#check Bochner.trace_equality
#check Bochner.contact_rigidity
#check Contact.strict_gap
#check Contact.continue_lt_one
#check Contact.segment_saturation
#check Flux.volume_strict
#check Peak.noValley
#check Critical.cancel_source

-- The integral test formulation and the pointwise equation on a regular chart.
#print Normal.LocalData.WeakOn
#print Normal.LocalData.weightedFlux
#print Normal.density
#check Normal.density_deriv
#check Normal.weak_to_pointwise
#check Normal.LocalData.weak_comp
#print Normal.LocalData.source
#print Normal.LocalData.rate
#print Normal.LocalData.corrected

-- Lemmas 2.3, 3.1 and 3.2 on the regular locus.
#check Normal.LocalData.weak_lemma_2_3
#check Normal.LocalData.weak_lemma_3_1
#check Normal.LocalData.weak_lemma_3_2
#print axioms Normal.LocalData.weak_lemma_2_3
#print axioms Normal.LocalData.weak_lemma_3_1
#print axioms Normal.LocalData.weak_lemma_3_2

-- Further fixed-height scalar estimates for the spherical factor.
#check Conformal.sphere_sub_two_strict
#check Conformal.sphere_sub_two_limit
#check Conformal.sphere_sub_two_glb
#check Conformal.sphere_two
#check Conformal.sphere_two_glb
#check Conformal.sphere_two_eq_iff
#check Conformal.sphere_two_threshold

-- Lemma 2.5, with locally Lipschitz test functions in one coordinate space.
#print Picone.grad
#print Picone.Weak
#print Picone.test
#check Picone.test_local
#check Picone.test_compact
#check Picone.grad_test
#check Picone.energy_integrable
#check Picone.picone_bound
#check Picone.weak_lemma_2_5
#print axioms Picone.weak_lemma_2_5

-- Lemma 2.2, the coercive variational equation and stability of its solution.
#check Dirichlet.solution_operator
#print axioms Dirichlet.solution_operator
#print axioms TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport

-- Theorem 1.5. Normalization of the weak equation and the explicit
-- profile calculation. No classification theorem is assumed here.
#check Normal.LocalData.weightedFlux_scale
#check Normal.LocalData.scaled_supremum
#check Normal.LocalData.weak_critical_scale
#print axioms Normal.LocalData.weak_critical_scale
#print CriticalBubble.scale
#print CriticalBubble.profile
#check CriticalBubble.profile_normalization
#check CriticalBubble.profile_deriv
#check CriticalBubble.deriv_zero
#check CriticalBubble.criticalF
#print axioms CriticalBubble.criticalF

-- Height restriction, extension of the source and the uniform radial estimate.
#check HeightExtension.source_extension
#print HeightExtension.ProfileBelow
#check HeightExtension.profileBelow_iff
#check HeightExtension.admissibleBelow_eq
#check HeightExtension.profileBelow_unique
#check HeightExtension.largest_height_and_limit
#check HeightExtension.uniform_radial_bound
#check HeightExtension.corollary_4_1_radial
#print axioms HeightExtension.corollary_4_1_radial

-- The weak Green transformation, its sign, and the polar model.
#check Green.primitive_normalization
#check Normal.LocalData.green_chart
#check Normal.LocalData.green_sign_iff
#check Green.polar_flux_length
#check Green.polar_distribution
#print axioms Normal.LocalData.green_chart
#print axioms Green.polar_distribution

-- Spectral estimates, including the Euclidean case.
#print Spectral.VolumeGrowth
#check Spectral.integrable_exp
#check Spectral.cutoff_mass_limit
#check Spectral.spectral_upper_bound
#check Spectral.euclidean_spectral
#print axioms Spectral.euclidean_spectral

-- The actual metric, differential, tangent bundle and Riemannian volume.
#print Intrinsic.Test
#print Intrinsic.Weak
#check Intrinsic.test_mem
#check Intrinsic.grad_test
#check Intrinsic.picone_pairing
#check Intrinsic.picone
#check Intrinsic.Weak.change_source
#check Intrinsic.Weak.noncompact_of_positive
#check Intrinsic.critical_normalization
#print axioms Intrinsic.critical_normalization
#check Intrinsic.norm_mgradient_le_of_lipschitzOn
#check Intrinsic.manifold_spectral_upper_bound
#check Intrinsic.manifold_spectral_of_model
#print axioms Intrinsic.manifold_spectral_of_model
#print Segment.BallComparison
#check Segment.radial_drop
#check Segment.unit_segment
#check Segment.sphere_frontier
#check Segment.distance_of_gradient
#check Segment.distance_of_limits
#check Segment.pole_segment
#check Segment.regular_contact
#print axioms Segment.regular_contact

-- Measurability of the intrinsic gradient and actual finite p-energy.
#check Intrinsic.measurable_of_local_distortion
#check Intrinsic.measurable_norm_mgradient
#check Intrinsic.energy_integrable
#check Intrinsic.lemma_2_5
#print axioms Intrinsic.lemma_2_5

-- Model volume comparison on rays up to the cut time.
#check Polar.riccati_trace
#check Polar.second_of_riccati
#check Polar.density_comparison
#print Polar.RadialData
#print Polar.PolarFormula
#check Polar.ball_volume
#check Polar.spectrum_of_polar_formula
#print axioms Polar.spectrum_of_polar_formula

-- Distributional change of variable for the Riemannian p-Laplacian.
#check Intrinsic.transform_test
#check Intrinsic.transform_flux
#check Intrinsic.weak_transform
#check Intrinsic.green_radius_norm
#check Intrinsic.green_density
#check Intrinsic.green_nonneg_iff
#check Intrinsic.green_identity
#print axioms Intrinsic.weak_transform
#print axioms Intrinsic.green_identity
