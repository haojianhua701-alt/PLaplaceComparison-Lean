module

import all NormalExtension
import all RegularSecant
import all RegularMetric
import all RegularFlux
import all RegularWeak
import all RegularDifference
import all DropDual
import all DropPower
import all DropSpace
import all DropEnergy
import all DropTests
import all ConformalComparison
import all ConformalConnection
import all ConformalCurvature
import all ConformalFactors
import all ConformalProfile
import all ConformalNormal
import all ZeroSourceBall
import all FirstSource
import all ContactMinimum
import all RegularSecond
import Lean.Util.CollectAxioms

#print PLaplace.Normal.AdaptedFrame
#print PLaplace.Dirichlet.Drop.Space
#print PLaplace.Dirichlet.Drop.Space.Local
#print PLaplace.Dirichlet.Drop.Space.Sobolev
#print PLaplace.Dirichlet.Drop.Space.BallSobolev
#print PLaplace.Dirichlet.Drop.Space.LipschitzTests
#print PLaplace.Dirichlet.Drop.Space.DenseTests
#print PLaplace.Dirichlet.Drop.Space.Subsolution
#print PLaplace.Normal.LocalData.rescaledNormal
#print PLaplace.Contact.UpperInequality

#check PLaplace.Normal.lemma_2_1_intrinsic
#print axioms PLaplace.Normal.lemma_2_1_intrinsic
#check PLaplace.Normal.AdaptedFrame.coordinate_ricci
#print axioms PLaplace.Normal.AdaptedFrame.coordinate_ricci
#check PLaplace.Normal.AdaptedFrame.compare_flux
#print axioms PLaplace.Normal.AdaptedFrame.compare_flux
#check PLaplace.Normal.regular_gradient_patch
#print axioms PLaplace.Normal.regular_gradient_patch
#check PLaplace.Normal.contact_ricci
#print axioms PLaplace.Normal.contact_ricci
#check PLaplace.Regular.regular_flux_patch
#print axioms PLaplace.Regular.regular_flux_patch
#check PLaplace.Regular.weak_chart
#print axioms PLaplace.Regular.weak_chart
#check PLaplace.Regular.regular_difference
#print axioms PLaplace.Regular.regular_difference
#check PLaplace.Dirichlet.Drop.Space.solve
#print axioms PLaplace.Dirichlet.Drop.Space.solve
#check PLaplace.Dirichlet.Drop.Space.extend_subsolution
#print axioms PLaplace.Dirichlet.Drop.Space.extend_subsolution
#check PLaplace.Dirichlet.Drop.Space.center_ball
#print axioms PLaplace.Dirichlet.Drop.Space.center_ball
#check PLaplace.Normal.LocalData.rescaledRicci_diagonal
#print axioms PLaplace.Normal.LocalData.rescaledRicci_diagonal
#check PLaplace.Normal.LocalData.rescaled_scalar
#print axioms PLaplace.Normal.LocalData.rescaled_scalar
#check PLaplace.Normal.LocalData.weak_normal_change
#print axioms PLaplace.Normal.LocalData.weak_normal_change
#check PLaplace.Normal.conformal_normal_manifold
#print axioms PLaplace.Normal.conformal_normal_manifold
#check PLaplace.Conformal.factor_negative
#print axioms PLaplace.Conformal.factor_negative
#check PLaplace.Normal.LocalData.profile_coefficients
#print axioms PLaplace.Normal.LocalData.profile_coefficients
#check PLaplace.Normal.LocalData.weak_normal_order_iff_gradient
#print axioms PLaplace.Normal.LocalData.weak_normal_order_iff_gradient
#check PLaplace.Normal.LocalData.weak_complete_factor
#print axioms PLaplace.Normal.LocalData.weak_complete_factor
#check PLaplace.Normal.LocalData.weak_hemisphere
#print axioms PLaplace.Normal.LocalData.weak_hemisphere
#check PLaplace.Normal.LocalData.weak_ball
#print axioms PLaplace.Normal.LocalData.weak_ball
#check PLaplace.Normal.LocalData.hemisphere_threshold_near_pole
#print axioms PLaplace.Normal.LocalData.hemisphere_threshold_near_pole
#check PLaplace.Conformal.normalized_zero_iff_affine
#print axioms PLaplace.Conformal.normalized_zero_iff_affine
#check PLaplace.VolumeTransfer.lemma_2_6_nonneg_smooth
#print axioms PLaplace.VolumeTransfer.lemma_2_6_nonneg_smooth
#check PLaplace.VolumeTransfer.minimum_on_ball
#print axioms PLaplace.VolumeTransfer.minimum_on_ball
#check PLaplace.WeakRay.barrier_first
#print axioms PLaplace.WeakRay.barrier_first
#check PLaplace.Contact.zero_at_center
#print axioms PLaplace.Contact.zero_at_center
#check PLaplace.Contact.propagate_chart
#print axioms PLaplace.Contact.propagate_chart
#check PLaplace.Regular.regular_energy
#print axioms PLaplace.Regular.regular_energy
#check PLaplace.Regular.regular_weak_second
#print axioms PLaplace.Regular.regular_weak_second


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`NormalExtension,
    `RegularSecant,
    `RegularMetric,
    `RegularFlux,
    `RegularWeak,
    `RegularDifference,
    `DropDual,
    `DropPower,
    `DropSpace,
    `DropEnergy,
    `DropTests,
    `ConformalComparison,
    `ConformalConnection,
    `ConformalCurvature,
    `ConformalFactors,
    `ConformalProfile,
    `ConformalNormal,
    `ZeroSourceBall,
    `FirstSource,
    `ContactMinimum,
    `RegularSecond]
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
