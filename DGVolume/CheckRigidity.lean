module

import all FactorWarped
import all FactorLength
import all FactorExtrema
import all FactorComparison
import all FactorGreen
import all FactorEndpoints
import all ContactSystem
import all ContactPropagation
import all RigidityFlow
import all RigidityRadial
import all RigidityMetric
import all LocalDropGlobal
import all GlobalComparison
import all GlobalRigidity
import all HyperbolicEquality
import all PoleStatement
import Lean.Util.CollectAxioms

#print PLaplace.Warped.normal
#print PLaplace.Warped.radialSec
#print PLaplace.Warped.tangentSec
#print PLaplace.Warped.values
#print PLaplace.Warped.comparisons
#print PLaplace.Conformal.approximating_curves
#print PLaplace.Normal.Comparisons
#print PLaplace.Normal.LocalData.FactorBounds
#print PLaplace.VolumeTransfer.GreenOn
#print PLaplace.VolumeTransfer.LogCharts
#print PLaplace.Rigidity.System
#print PLaplace.Rigidity.Patches
#print PLaplace.Rigidity.Transition
#print PLaplace.VolumeTransfer.EqualityCharts
#print PLaplace.VolumeTransfer.PolarConclusion
#print PLaplace.VolumeTransfer.HyperbolicMetric
#print PLaplace.VolumeTransfer.inverseHeight

#check PLaplace.Manuscript.radial_curvature_extrema
#print axioms PLaplace.Manuscript.radial_curvature_extrema
#check PLaplace.Manuscript.radial_normal_criterion
#print axioms PLaplace.Manuscript.radial_normal_criterion
#check PLaplace.Manuscript.radial_length_criterion
#print axioms PLaplace.Manuscript.radial_length_criterion
#check PLaplace.Conformal.complete_from_curves
#print axioms PLaplace.Conformal.complete_from_curves
#check PLaplace.Conformal.ray_complete_iff
#print axioms PLaplace.Conformal.ray_complete_iff
#check PLaplace.Normal.radius_smooth
#print axioms PLaplace.Normal.radius_smooth
#check PLaplace.Normal.comparisons_of_distance
#print axioms PLaplace.Normal.comparisons_of_distance
#check PLaplace.VolumeTransfer.green_from_distance
#print axioms PLaplace.VolumeTransfer.green_from_distance
#check PLaplace.Conformal.complete_model_factors
#print axioms PLaplace.Conformal.complete_model_factors
#check PLaplace.Conformal.model_equality_factors
#print axioms PLaplace.Conformal.model_equality_factors
#check PLaplace.VolumeTransfer.logarithmic_manifold
#print axioms PLaplace.VolumeTransfer.logarithmic_manifold
#check PLaplace.VolumeTransfer.shifted_manifold
#print axioms PLaplace.VolumeTransfer.shifted_manifold
#check PLaplace.VolumeTransfer.bounded_gradient
#print axioms PLaplace.VolumeTransfer.bounded_gradient
#check PLaplace.VolumeTransfer.global_super_gradient
#print axioms PLaplace.VolumeTransfer.global_super_gradient
#check PLaplace.Rigidity.hessian_entry
#print axioms PLaplace.Rigidity.hessian_entry
#check PLaplace.Rigidity.contact_system
#print axioms PLaplace.Rigidity.contact_system
#check PLaplace.Rigidity.Transition.estimate
#print axioms PLaplace.Rigidity.Transition.estimate
#check PLaplace.Rigidity.unit_near
#print axioms PLaplace.Rigidity.unit_near
#check PLaplace.Rigidity.component_system
#print axioms PLaplace.Rigidity.component_system
#check PLaplace.Rigidity.System.geodesic
#print axioms PLaplace.Rigidity.System.geodesic
#check PLaplace.Rigidity.System.metric_derivative
#print axioms PLaplace.Rigidity.System.metric_derivative
#check PLaplace.Rigidity.normalized_metric
#print axioms PLaplace.Rigidity.normalized_metric
#check PLaplace.Rigidity.strip_endpoint
#print axioms PLaplace.Rigidity.strip_endpoint
#check PLaplace.Rigidity.first_exit
#print axioms PLaplace.Rigidity.first_exit
#check PLaplace.Rigidity.System.along_geodesic
#print axioms PLaplace.Rigidity.System.along_geodesic
#check PLaplace.Rigidity.whole_component
#print axioms PLaplace.Rigidity.whole_component
#check PLaplace.Rigidity.single_pole
#print axioms PLaplace.Rigidity.single_pole
#check PLaplace.Rigidity.radial_velocity
#print axioms PLaplace.Rigidity.radial_velocity
#check PLaplace.Rigidity.round_curve
#print axioms PLaplace.Rigidity.round_curve
#check PLaplace.Rigidity.angular_ode
#print axioms PLaplace.Rigidity.angular_ode
#check PLaplace.Rigidity.angular_limit
#print axioms PLaplace.Rigidity.angular_limit
#check PLaplace.Rigidity.angular_metric
#print axioms PLaplace.Rigidity.angular_metric
#check PLaplace.Rigidity.global_polar
#print axioms PLaplace.Rigidity.global_polar
#check PLaplace.Rigidity.proposition47
#print axioms PLaplace.Rigidity.proposition47
#check PLaplace.VolumeTransfer.global_comparison
#print axioms PLaplace.VolumeTransfer.global_comparison
#check PLaplace.VolumeTransfer.global_rigidity
#print axioms PLaplace.VolumeTransfer.global_rigidity
#check PLaplace.VolumeTransfer.super_rigidity
#print axioms PLaplace.VolumeTransfer.super_rigidity
#check PLaplace.VolumeTransfer.PolarConclusion.metric
#print axioms PLaplace.VolumeTransfer.PolarConclusion.metric
#check PLaplace.VolumeTransfer.sharp_and_hyperbolic
#print axioms PLaplace.VolumeTransfer.sharp_and_hyperbolic
#check PLaplace.VolumeTransfer.proposition_4_7
#print axioms PLaplace.VolumeTransfer.proposition_4_7


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`FactorWarped,
    `FactorLength,
    `FactorExtrema,
    `FactorComparison,
    `FactorGreen,
    `FactorEndpoints,
    `ContactSystem,
    `ContactPropagation,
    `RigidityFlow,
    `RigidityRadial,
    `RigidityMetric,
    `LocalDropGlobal,
    `GlobalComparison,
    `GlobalRigidity,
    `HyperbolicEquality,
    `PoleStatement]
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
