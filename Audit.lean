import PLaplaceComparison
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Audit.lean` after the build. Traverse every theorem
in the imported companion modules, including private lemmas, in a shared
dependency traversal. Refuse project axioms and dependencies beyond Lean's
standard classical foundations. The count below is a declaration count,
not a count of completed manuscript results.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    unless modName.toString.startsWith "PLaplaceComparison." do continue
    modules := modules + 1
    let mut count := 0
    for ci in modData.constants do
      match ci with
      | .axiomInfo _ => throwError "Local axiom {ci.name}"
      | .thmInfo _ => count := count + 1
      | _ => continue
      let (_, s) := ((CollectAxioms.collect ci.name).run env).run state
      state := s
    logInfo m!"{modName} checked ({count} theorem declarations, including generated proofs)"
  if modules != 7 then throwError "Expected seven companion modules, received {modules}"
  logInfo m!"Transitive theorem dependencies {state.axioms}"
  for ax in state.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unapproved axiom dependency {ax}"
  logInfo m!"Audit passed for {modules} modules. Axiom dependencies {state.axioms}"
