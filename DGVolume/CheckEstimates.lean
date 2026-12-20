module

import all CriterionSource
import all CriticalProfile
import all CriterionTests
import all Criterion
import all Selection
import all SelectionSource
import all SelectionLimit
import all SelectionWeak
import Lean.Util.CollectAxioms

#print PLaplace.Selection.Pick

#check PLaplace.CriticalBubble.profile_branch
#print axioms PLaplace.CriticalBubble.profile_branch
#check PLaplace.Euclidean.criterion_counterexample
#print axioms PLaplace.Euclidean.criterion_counterexample
#check PLaplace.Euclidean.theorem_1_2_necessity
#print axioms PLaplace.Euclidean.theorem_1_2_necessity
#check PLaplace.Selection.select
#print axioms PLaplace.Selection.select
#check PLaplace.Selection.expanding_sources
#print axioms PLaplace.Selection.expanding_sources
#check PLaplace.Selection.Pick.weak_normalized
#print axioms PLaplace.Selection.Pick.weak_normalized


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`CriterionSource,
    `CriticalProfile,
    `CriterionTests,
    `Criterion,
    `Selection,
    `SelectionSource,
    `SelectionLimit,
    `SelectionWeak]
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
