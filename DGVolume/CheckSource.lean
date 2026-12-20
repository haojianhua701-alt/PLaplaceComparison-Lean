module

import all BarrierScale
import all CriticalApproximation
import all CriticalPlateau
import all CriticalReduction
import all ExpandingExclusion
import all FlatExclusion
import all LocalControl
import all LocalDropCover
import all LocalDropSelection
import all LocalSource
import all SharpManifold
import all SourceBounds
import all TranslatedBall
import all TranslatedScale
import all UnscaledCharts
import all SmallDensity
import all VolumeIdentification
import all ModelEquality
import all VolumeAgreement
import all SmallOscillation
import all VolumeConsequences
import Lean.Util.CollectAxioms

#print PLaplace.Continuation.cap
#print PLaplace.Continuation.plateau
#print PLaplace.VolumeTransfer.BallSolution
#print PLaplace.Selection.BallForms
#print PLaplace.Selection.CenterControl
#print PLaplace.Selection.LocalEstimate
#print PLaplace.Selection.ShiftCharts
#print PLaplace.Selection.ManifoldData
#print PLaplace.Selection.ScaledSolution
#print PLaplace.Selection.Sample
#print PLaplace.SmallDensity.Frames
#print PLaplace.SmallDensity.Conditional

#check PLaplace.Continuation.barrier_scale
#print axioms PLaplace.Continuation.barrier_scale
#check PLaplace.Continuation.cap_le
#print axioms PLaplace.Continuation.cap_le
#check PLaplace.Continuation.cap_deriv
#print axioms PLaplace.Continuation.cap_deriv
#check PLaplace.Continuation.cap_c1
#print axioms PLaplace.Continuation.cap_c1
#check PLaplace.Continuation.cap_mono
#print axioms PLaplace.Continuation.cap_mono
#check PLaplace.Continuation.cap_tendsto
#print axioms PLaplace.Continuation.cap_tendsto
#check PLaplace.Continuation.approximate_plateau
#print axioms PLaplace.Continuation.approximate_plateau
#check PLaplace.Continuation.plateau_subcritical
#print axioms PLaplace.Continuation.plateau_subcritical
#check PLaplace.Continuation.critical_plateau_window
#print axioms PLaplace.Continuation.critical_plateau_window
#check PLaplace.VolumeTransfer.local_translated
#print axioms PLaplace.VolumeTransfer.local_translated
#check PLaplace.VolumeTransfer.local_scaled
#print axioms PLaplace.VolumeTransfer.local_scaled
#check PLaplace.VolumeTransfer.expanding_exclusion
#print axioms PLaplace.VolumeTransfer.expanding_exclusion
#check PLaplace.VolumeTransfer.comparison_from_local
#print axioms PLaplace.VolumeTransfer.comparison_from_local
#check PLaplace.Selection.critical_power
#print axioms PLaplace.Selection.critical_power
#check PLaplace.Selection.exclude_flat
#print axioms PLaplace.Selection.exclude_flat
#check PLaplace.Selection.tail_extension
#print axioms PLaplace.Selection.tail_extension
#check PLaplace.Selection.logarithmic_family
#print axioms PLaplace.Selection.logarithmic_family
#check PLaplace.Selection.CenterControl.local_estimate
#print axioms PLaplace.Selection.CenterControl.local_estimate
#check PLaplace.Selection.CenterControl.no_entire
#print axioms PLaplace.Selection.CenterControl.no_entire
#check PLaplace.Selection.CenterControl.global_gradient
#print axioms PLaplace.Selection.CenterControl.global_gradient
#check PLaplace.Selection.ManifoldData.rescale
#print axioms PLaplace.Selection.ManifoldData.rescale
#check PLaplace.Selection.expanding_selection
#print axioms PLaplace.Selection.expanding_selection
#check PLaplace.Selection.compact_selection
#print axioms PLaplace.Selection.compact_selection
#check PLaplace.Selection.no_bad_sequence
#print axioms PLaplace.Selection.no_bad_sequence
#check PLaplace.Selection.proposition_3_10
#print axioms PLaplace.Selection.proposition_3_10
#check PLaplace.Selection.local_comparison
#print axioms PLaplace.Selection.local_comparison
#check PLaplace.Selection.liouville
#print axioms PLaplace.Selection.liouville
#check PLaplace.Selection.bounded_from_source
#print axioms PLaplace.Selection.bounded_from_source
#check PLaplace.Selection.ManifoldData.unchanged
#print axioms PLaplace.Selection.ManifoldData.unchanged
#check PLaplace.Selection.ManifoldData.whole_balls
#print axioms PLaplace.Selection.ManifoldData.whole_balls
#check PLaplace.SmallDensity.select
#print axioms PLaplace.SmallDensity.select
#check PLaplace.SmallDensity.log_lower
#print axioms PLaplace.SmallDensity.log_lower
#check PLaplace.SmallDensity.mass_on_ball
#print axioms PLaplace.SmallDensity.mass_on_ball
#check PLaplace.SmallDensity.small_density
#print axioms PLaplace.SmallDensity.small_density
#check PLaplace.VolumeTransfer.volume_chart_lintegral
#print axioms PLaplace.VolumeTransfer.volume_chart_lintegral
#check PLaplace.VolumeTransfer.volume_chart_restrict
#print axioms PLaplace.VolumeTransfer.volume_chart_restrict
#check PLaplace.SmallDensity.ratio_pos
#print axioms PLaplace.SmallDensity.ratio_pos
#check PLaplace.SmallDensity.volume_ratio
#print axioms PLaplace.SmallDensity.volume_ratio
#check PLaplace.VolumeTransfer.chart_density_agreement
#print axioms PLaplace.VolumeTransfer.chart_density_agreement
#check PLaplace.VolumeTransfer.volume_agreement
#print axioms PLaplace.VolumeTransfer.volume_agreement
#check PLaplace.VolumeTransfer.weak_chart_dV
#print axioms PLaplace.VolumeTransfer.weak_chart_dV
#check PLaplace.VolumeTransfer.model_realizes
#print axioms PLaplace.VolumeTransfer.model_realizes
#check PLaplace.SmallDensity.conditional
#print axioms PLaplace.SmallDensity.conditional
#check PLaplace.SmallDensity.scaled_bound
#print axioms PLaplace.SmallDensity.scaled_bound
#check PLaplace.SmallDensity.power_H
#print axioms PLaplace.SmallDensity.power_H
#check PLaplace.SmallDensity.exp_H
#print axioms PLaplace.SmallDensity.exp_H
#check PLaplace.SmallDensity.exp_shift
#print axioms PLaplace.SmallDensity.exp_shift
#check PLaplace.SmallDensity.power_oscillation
#print axioms PLaplace.SmallDensity.power_oscillation
#check PLaplace.SmallDensity.exponential_oscillation
#print axioms PLaplace.SmallDensity.exponential_oscillation
#check PLaplace.SmallDensity.final_bound
#print axioms PLaplace.SmallDensity.final_bound
#check PLaplace.VolumeTransfer.intrinsic_of_smooth
#print axioms PLaplace.VolumeTransfer.intrinsic_of_smooth
#check PLaplace.VolumeTransfer.regular_weak_second_dV
#print axioms PLaplace.VolumeTransfer.regular_weak_second_dV
#check PLaplace.VolumeTransfer.critical_on_manifold
#print axioms PLaplace.VolumeTransfer.critical_on_manifold
#check PLaplace.SmallDensity.density_at_scale
#print axioms PLaplace.SmallDensity.density_at_scale
#check PLaplace.SmallDensity.power_estimate
#print axioms PLaplace.SmallDensity.power_estimate
#check PLaplace.SmallDensity.exponential_density
#print axioms PLaplace.SmallDensity.exponential_density
#check PLaplace.SmallDensity.exponential_lower
#print axioms PLaplace.SmallDensity.exponential_lower
#check PLaplace.SmallDensity.exp_positive_H
#print axioms PLaplace.SmallDensity.exp_positive_H
#check PLaplace.SmallDensity.exponential_estimate
#print axioms PLaplace.SmallDensity.exponential_estimate
#check PLaplace.SmallDensity.proposition_2_7_power
#print axioms PLaplace.SmallDensity.proposition_2_7_power
#check PLaplace.SmallDensity.proposition_2_7_exponential
#print axioms PLaplace.SmallDensity.proposition_2_7_exponential


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`BarrierScale,
    `CriticalApproximation,
    `CriticalPlateau,
    `CriticalReduction,
    `ExpandingExclusion,
    `FlatExclusion,
    `LocalControl,
    `LocalDropCover,
    `LocalDropSelection,
    `LocalSource,
    `SharpManifold,
    `SourceBounds,
    `TranslatedBall,
    `TranslatedScale,
    `UnscaledCharts,
    `SmallDensity,
    `VolumeIdentification,
    `ModelEquality,
    `VolumeAgreement,
    `SmallOscillation,
    `VolumeConsequences]
  let mut seen : Nat := 0
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    unless required.contains modName do continue
    let mut count : Nat := 0
    for ci in modData.constants do
      match ci with
      | .axiomInfo _ => throwError "Local axiom {ci.name}"
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => count := count + 1
      | _ => continue
      for ax in (← Lean.collectAxioms ci.name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {ci.name}"
    if count == 0 then throwError "Empty module {modName}"
    seen := seen + 1
    logInfo m!"Checked {modName} ({count} declarations)"
  if seen != required.length then throwError "Missing modules"
  logInfo m!"Axiom audit passed for {seen} modules"
