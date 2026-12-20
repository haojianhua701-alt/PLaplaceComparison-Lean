module

import all EuclideanObstruction
import all EuclideanRegular
import all RadialWeak
import all ManifoldObstruction
import all WeightedObstruction
import all ExponentialPair
import all MetricVolume
import all SpectralRicci
import all VolumeAbsolute
import all VolumeSpectral
import all ModelTransfer
import Lean.Util.CollectAxioms

#print PLaplace.Euclidean.grad
#print PLaplace.Euclidean.BallSolution
#print PLaplace.Intrinsic.Test
#print PLaplace.VolumeTransfer.WeakOn
#print PLaplace.VolumeTransfer.dV

#check PLaplace.Euclidean.proposition_3_6_necessary
#print axioms PLaplace.Euclidean.proposition_3_6_necessary
#check PLaplace.Euclidean.proposition_3_6_exponential
#print axioms PLaplace.Euclidean.proposition_3_6_exponential
#check PLaplace.VolumeTransfer.proposition_3_6_entire
#print axioms PLaplace.VolumeTransfer.proposition_3_6_entire
#check PLaplace.VolumeTransfer.lemma_2_5
#print axioms PLaplace.VolumeTransfer.lemma_2_5
#check PLaplace.VolumeTransfer.proposition_4_1
#print axioms PLaplace.VolumeTransfer.proposition_4_1


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`EuclideanObstruction,
    `EuclideanRegular,
    `RadialWeak,
    `ManifoldObstruction,
    `WeightedObstruction,
    `ExponentialPair,
    `MetricVolume,
    `SpectralRicci,
    `VolumeAbsolute,
    `VolumeSpectral,
    `ModelTransfer]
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
