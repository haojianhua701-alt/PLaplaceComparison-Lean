module

import all BallSpheres
import all ConstantBarrier
import all RangedCritical
import all RangedEscape
import all RangedFast
import all RangedProfiles
import all RangedRadius
import all RangedSuper
import all SuperAnnulus
import all SuperBall
import all SuperFloor
import Lean.Util.CollectAxioms

#print PLaplace.VolumeTransfer.superConstant

#check PLaplace.Manuscript.proposition_3_11_radial
#print axioms PLaplace.Manuscript.proposition_3_11_radial
#check PLaplace.VolumeTransfer.proposition_3_11_super
#print axioms PLaplace.VolumeTransfer.proposition_3_11_super


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`BallSpheres,
    `ConstantBarrier,
    `RangedCritical,
    `RangedEscape,
    `RangedFast,
    `RangedProfiles,
    `RangedRadius,
    `RangedSuper,
    `SuperAnnulus,
    `SuperBall,
    `SuperFloor]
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
