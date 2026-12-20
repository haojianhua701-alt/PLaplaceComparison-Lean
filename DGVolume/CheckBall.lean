module

import all WeakRay
import all PolarIntegral
import all PolarRatio
import all RayComparison
import all PolarExcess
import all ExcessTest
import all StrictBall
import all BallComparison
import all StrictBarrier
import all AnnulusRay
import all AnnulusTest
import all AnnulusComparison
import all ContactBall
import Lean.Util.CollectAxioms

#print PLaplace.Existence.weight
#print PLaplace.WeakRay.barrier
#print PLaplace.WeakRay.annulusProfile

#check PLaplace.PolarIntegral.ball_integral_polar
#print axioms PLaplace.PolarIntegral.ball_integral_polar
#check PLaplace.PolarIntegral.polar_ratio_on
#print axioms PLaplace.PolarIntegral.polar_ratio_on
#check PLaplace.WeakRay.barrier_branch_strict
#print axioms PLaplace.WeakRay.barrier_branch_strict
#check PLaplace.WeakRay.barrier_tendsto
#print axioms PLaplace.WeakRay.barrier_tendsto
#check PLaplace.VolumeTransfer.lemma_2_6
#print axioms PLaplace.VolumeTransfer.lemma_2_6
#check PLaplace.VolumeTransfer.annulus_comparison
#print axioms PLaplace.VolumeTransfer.annulus_comparison
#check PLaplace.VolumeTransfer.strict_crossing
#print axioms PLaplace.VolumeTransfer.strict_crossing
#check PLaplace.VolumeTransfer.ballComparison_of_ricci
#print axioms PLaplace.VolumeTransfer.ballComparison_of_ricci
#check PLaplace.VolumeTransfer.regular_contact_of_distance
#print axioms PLaplace.VolumeTransfer.regular_contact_of_distance


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`WeakRay,
    `PolarIntegral,
    `PolarRatio,
    `RayComparison,
    `PolarExcess,
    `ExcessTest,
    `StrictBall,
    `BallComparison,
    `StrictBarrier,
    `AnnulusRay,
    `AnnulusTest,
    `AnnulusComparison,
    `ContactBall]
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
