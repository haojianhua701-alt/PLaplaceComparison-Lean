import PLaplaceComparison
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Audit.lean` after the build. Traverse every theorem
in the imported companion modules, including private lemmas, using the
public axiom dependency API. Refuse project axioms and dependencies beyond Lean's
standard classical foundations. The count below is a declaration count,
not a count of completed manuscript results.
-/

open Lean in
run_cmd do
  let env ← getEnv
  if env.header.isModule then
    throwError "Audit requires full imports to include private lemmas"
  let mut deps : Array Name := #[]
  let combined := env.header.moduleNames.contains `PLaplaceCombined
  if combined != env.header.moduleNames.contains `PLaplaceApplications then
    throwError "Incomplete pair of combined modules"
  let mut rootCount : Nat := 0
  let mut modules : Nat := 0
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    let root := modName == `PLaplaceComparison || modName == `PLaplaceCombined
      || modName == `PLaplaceApplications
    unless root || modName.toString.startsWith "PLaplaceComparison." do continue
    unless root do modules := modules + 1
    let mut count : Nat := 0
    for ci in modData.constants do
      match ci with
      | .axiomInfo _ => throwError "Local axiom {ci.name}"
      | .thmInfo _ => count := count + 1
      | .defnInfo _ | .opaqueInfo _ => pure ()
      | _ => continue
      for ax in (← Lean.collectAxioms ci.name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unapproved axiom dependency {ax} in {ci.name}"
        unless deps.contains ax do deps := deps.push ax
    if root then rootCount := rootCount + count
    logInfo m!"{modName} checked ({count} theorem declarations, including generated proofs)"
  let mut expected : Nat := 0
  for file in ← System.FilePath.readDir "PLaplaceComparison" do
    unless file.fileName.endsWith ".lean" do continue
    let name := ("PLaplaceComparison." ++ (file.fileName.dropEnd 5).toString).toName
    unless combined || env.header.moduleNames.contains name do
      throwError "Missing companion module {name}"
    expected := expected + 1
  if combined then
    if expected == 0 || modules != 0 || rootCount < expected then
      throwError "Unexpected combined import or missing theorems"
    logInfo m!"Audit passed for both combined modules. Axiom dependencies {deps}"
    return
  if expected == 0 || modules != expected then
    throwError "Expected {expected} companion modules, received {modules}"
  logInfo m!"Transitive theorem dependencies {deps}"
  logInfo m!"Audit passed for {modules} modules. Axiom dependencies {deps}"
