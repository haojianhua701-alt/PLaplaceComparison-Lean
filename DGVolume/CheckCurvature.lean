module

import all BoundaryComparison
import all CompareProfiles
import all CriticalEscape
import all CriticalFast
import all CriticalLocal
import all EntireSpeed
import all EqualPole
import all GapContact
import all GapPositive
import all LimitProfiles
import all LocalRadius
import all PhaseContact
import all PowerRescale
import all PowerTail
import all ShootingGap
import all StrictCurvature
import all SuperFast
import Lean.Util.CollectAxioms

#print PLaplace.Phase.Slide.Fast
#print PLaplace.Phase.Slide.gap

#check PLaplace.Manuscript.corollary_4_2
#print axioms PLaplace.Manuscript.corollary_4_2
#check PLaplace.Manuscript.corollary_4_2_power
#print axioms PLaplace.Manuscript.corollary_4_2_power


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`BoundaryComparison,
    `CompareProfiles,
    `CriticalEscape,
    `CriticalFast,
    `CriticalLocal,
    `EntireSpeed,
    `EqualPole,
    `GapContact,
    `GapPositive,
    `LimitProfiles,
    `LocalRadius,
    `PhaseContact,
    `PowerRescale,
    `PowerTail,
    `ShootingGap,
    `StrictCurvature,
    `SuperFast]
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
