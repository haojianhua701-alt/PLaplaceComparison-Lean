module

import all Mollify
import all ChartLimit
import all ChartPatch
import all LocalizeTests
import all SmoothWeak
import all ExtendTests
import all SmoothResults
import Lean.Util.CollectAxioms

#print PLaplace.VolumeTransfer.SmoothWeakOn
#print PLaplace.VolumeTransfer.pairFlux

#check PLaplace.Smoothing.mollify
#print axioms PLaplace.Smoothing.mollify
#check PLaplace.VolumeTransfer.ae_chart_limit
#print axioms PLaplace.VolumeTransfer.ae_chart_limit
#check PLaplace.VolumeTransfer.SmoothWeakOn.extend
#print axioms PLaplace.VolumeTransfer.SmoothWeakOn.extend
#check PLaplace.VolumeTransfer.extend_dV
#print axioms PLaplace.VolumeTransfer.extend_dV
#check PLaplace.VolumeTransfer.lemma_2_5_smooth
#print axioms PLaplace.VolumeTransfer.lemma_2_5_smooth
#check PLaplace.VolumeTransfer.lemma_2_6_smooth
#print axioms PLaplace.VolumeTransfer.lemma_2_6_smooth
#check PLaplace.VolumeTransfer.annulus_comparison_smooth
#print axioms PLaplace.VolumeTransfer.annulus_comparison_smooth
#check PLaplace.VolumeTransfer.proposition_3_6_entire_smooth
#print axioms PLaplace.VolumeTransfer.proposition_3_6_entire_smooth
#check PLaplace.VolumeTransfer.proposition_4_1_smooth
#print axioms PLaplace.VolumeTransfer.proposition_4_1_smooth


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`Mollify,
    `ChartLimit,
    `ChartPatch,
    `LocalizeTests,
    `SmoothWeak,
    `ExtendTests,
    `SmoothResults]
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
