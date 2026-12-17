import PLaplaceComparison

/-!
# Statement index for the manuscript

Each #check prints the actual type with its inputs. Numbering follows the
41-page PDF. Entries indicate steps inside the named results, not formal
proofs of all the conclusions of those results.
-/

open PLaplace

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
