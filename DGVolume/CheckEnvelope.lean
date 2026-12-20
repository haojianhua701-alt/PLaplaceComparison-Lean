module

import all SpeedDecay
import all HeightSpeed
import all RadialEnvelope
import all RadialOrder
import all MatchedRadius
import all RadialContact
import all RadialSharp
import all RadialConstants
import all SlopeRange
import Lean.Util.CollectAxioms

#print PLaplace.Phase.Slide.speed
#print PLaplace.Phase.Slide.slopes

#check PLaplace.Manuscript.radial_sharp
#print axioms PLaplace.Manuscript.radial_sharp
#check PLaplace.Manuscript.radial_constants
#print axioms PLaplace.Manuscript.radial_constants
#check PLaplace.Manuscript.slopes_bounds
#print axioms PLaplace.Manuscript.slopes_bounds
#check PLaplace.Phase.Slide.height_speed_cont
#print axioms PLaplace.Phase.Slide.height_speed_cont


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`SpeedDecay,
    `HeightSpeed,
    `RadialEnvelope,
    `RadialOrder,
    `MatchedRadius,
    `RadialContact,
    `RadialSharp,
    `RadialConstants,
    `SlopeRange]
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
