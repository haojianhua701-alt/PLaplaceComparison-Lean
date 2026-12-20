module

import all AllSlopes
import all BranchEnergy
import all Elasticity
import all EnergyBounds
import all ExtendParameter
import all GreenShape
import all GreenTail
import all HeightDerivative
import all HeightInterval
import all InteriorToZero
import all PoleBounds
import all PoleCompact
import all PoleLinear
import all PoleVariation
import all RadialExtrema
import all SlopeCompletion
import all TerminalBounds
import all TerminalVariation
import all WronskianBridge
import all WronskianModel
import all WronskianSign
import all WronskianXi
import all GlobalSuper
import Lean.Util.CollectAxioms

#print PLaplace.Phase.elasticity
#print PLaplace.Existence.admissible
#print PLaplace.Phase.Slide.slopes

#check PLaplace.Phase.Slide.pole_variation
#print axioms PLaplace.Phase.Slide.pole_variation
#check PLaplace.Phase.Slide.first_zero_decreases
#print axioms PLaplace.Phase.Slide.first_zero_decreases
#check PLaplace.Manuscript.lemma_5_2
#print axioms PLaplace.Manuscript.lemma_5_2
#check PLaplace.Manuscript.radial_extrema
#print axioms PLaplace.Manuscript.radial_extrema
#check PLaplace.VolumeTransfer.global_super_height
#print axioms PLaplace.VolumeTransfer.global_super_height


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`AllSlopes,
    `BranchEnergy,
    `Elasticity,
    `EnergyBounds,
    `ExtendParameter,
    `GreenShape,
    `GreenTail,
    `HeightDerivative,
    `HeightInterval,
    `InteriorToZero,
    `PoleBounds,
    `PoleCompact,
    `PoleLinear,
    `PoleVariation,
    `RadialExtrema,
    `SlopeCompletion,
    `TerminalBounds,
    `TerminalVariation,
    `WronskianBridge,
    `WronskianModel,
    `WronskianSign,
    `WronskianXi,
    `GlobalSuper]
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
