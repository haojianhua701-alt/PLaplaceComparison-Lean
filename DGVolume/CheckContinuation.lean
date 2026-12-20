module

import all ContinuationSpeed
import all ContinuationPairs
import all ContinuationEnvelope
import all ContinuationBand
import all ContinuationRegular
import all ContinuationShift
import all ContinuationPatch
import all ContinuationSharp
import all ContinuationUniform
import all ExpandingComparison
import all ExpandingGap
import all PerturbWindow
import all NormalizedLimit
import all LocalDropTest
import all LocalDropBound
import all LocalDropEstimate
import Lean.Util.CollectAxioms

#print PLaplace.Continuation.Bounds
#print PLaplace.Continuation.ratio
#print PLaplace.Continuation.Q
#print PLaplace.Continuation.ModelBall
#print PLaplace.Continuation.Charts
#print PLaplace.Continuation.slopes
#print PLaplace.Continuation.ExpandingCharts
#print PLaplace.Dirichlet.Drop.Superlevel.Patch
#print PLaplace.Dirichlet.Drop.Superlevel.Ball
#print PLaplace.Dirichlet.Drop.Superlevel.AtScale
#print PLaplace.Dirichlet.Drop.Superlevel.Frame

#check PLaplace.Continuation.moving_level
#print axioms PLaplace.Continuation.moving_level
#check PLaplace.Continuation.level_continuous
#print axioms PLaplace.Continuation.level_continuous
#check PLaplace.Continuation.uniform_level
#print axioms PLaplace.Continuation.uniform_level
#check PLaplace.Continuation.Bounds.compact_extract
#print axioms PLaplace.Continuation.Bounds.compact_extract
#check PLaplace.Continuation.Bounds.compact
#print axioms PLaplace.Continuation.Bounds.compact
#check PLaplace.Continuation.Bounds.Q_eq
#print axioms PLaplace.Continuation.Bounds.Q_eq
#check PLaplace.Continuation.Bounds.continuous_envelope
#print axioms PLaplace.Continuation.Bounds.continuous_envelope
#check PLaplace.Continuation.Bounds.first_contact
#print axioms PLaplace.Continuation.Bounds.first_contact
#check PLaplace.Continuation.Bounds.approximate_contact
#print axioms PLaplace.Continuation.Bounds.approximate_contact
#check PLaplace.Continuation.finite_regular
#print axioms PLaplace.Continuation.finite_regular
#check PLaplace.Continuation.inverse_regular
#print axioms PLaplace.Continuation.inverse_regular
#check PLaplace.Continuation.gradient_finite
#print axioms PLaplace.Continuation.gradient_finite
#check PLaplace.Continuation.band_coefficients
#print axioms PLaplace.Continuation.band_coefficients
#check PLaplace.Continuation.escape
#print axioms PLaplace.Continuation.escape
#check PLaplace.Continuation.to_entire
#print axioms PLaplace.Continuation.to_entire
#check PLaplace.Continuation.translated_drop
#print axioms PLaplace.Continuation.translated_drop
#check PLaplace.Continuation.shift_to_zero
#print axioms PLaplace.Continuation.shift_to_zero
#check PLaplace.Continuation.shifted_gap
#print axioms PLaplace.Continuation.shifted_gap
#check PLaplace.Continuation.strict_at_centers
#print axioms PLaplace.Continuation.strict_at_centers
#check PLaplace.Continuation.strict_fixed
#print axioms PLaplace.Continuation.strict_fixed
#check PLaplace.Continuation.strict_branch
#print axioms PLaplace.Continuation.strict_branch
#check PLaplace.Continuation.height_strict
#print axioms PLaplace.Continuation.height_strict
#check PLaplace.Continuation.sharp_from_charts
#print axioms PLaplace.Continuation.sharp_from_charts
#check PLaplace.Continuation.source_deriv
#print axioms PLaplace.Continuation.source_deriv
#check PLaplace.Continuation.size_estimate
#print axioms PLaplace.Continuation.size_estimate
#check PLaplace.Continuation.moving_size
#print axioms PLaplace.Continuation.moving_size
#check PLaplace.Continuation.uniform_size
#print axioms PLaplace.Continuation.uniform_size
#check PLaplace.Continuation.uniform_drop
#print axioms PLaplace.Continuation.uniform_drop
#check PLaplace.Continuation.expanding_comparison
#print axioms PLaplace.Continuation.expanding_comparison
#check PLaplace.Continuation.diagonal_gap
#print axioms PLaplace.Continuation.diagonal_gap
#check PLaplace.Continuation.perturb_window
#print axioms PLaplace.Continuation.perturb_window
#check PLaplace.Continuation.subcritical_window
#print axioms PLaplace.Continuation.subcritical_window
#check PLaplace.Selection.limit_growth
#print axioms PLaplace.Selection.limit_growth
#check PLaplace.Selection.limit_subcritical
#print axioms PLaplace.Selection.limit_subcritical
#check PLaplace.Selection.normalize_c1
#print axioms PLaplace.Selection.normalize_c1
#check PLaplace.Selection.bound_derivatives
#print axioms PLaplace.Selection.bound_derivatives
#check PLaplace.Dirichlet.Drop.Superlevel.absorb
#print axioms PLaplace.Dirichlet.Drop.Superlevel.absorb
#check PLaplace.Dirichlet.Drop.Superlevel.localized
#print axioms PLaplace.Dirichlet.Drop.Superlevel.localized
#check PLaplace.Dirichlet.Drop.Superlevel.weak_exp
#print axioms PLaplace.Dirichlet.Drop.Superlevel.weak_exp
#check PLaplace.Dirichlet.Drop.Superlevel.uniform
#print axioms PLaplace.Dirichlet.Drop.Superlevel.uniform
#check PLaplace.Dirichlet.Drop.Superlevel.contact
#print axioms PLaplace.Dirichlet.Drop.Superlevel.contact
#check PLaplace.Dirichlet.Drop.Superlevel.traceZ
#print axioms PLaplace.Dirichlet.Drop.Superlevel.traceZ
#check PLaplace.Dirichlet.Drop.Superlevel.log_exclusion
#print axioms PLaplace.Dirichlet.Drop.Superlevel.log_exclusion
#check PLaplace.Dirichlet.Drop.Superlevel.select_gradient
#print axioms PLaplace.Dirichlet.Drop.Superlevel.select_gradient
#check PLaplace.Dirichlet.Drop.Superlevel.Frame.identities
#print axioms PLaplace.Dirichlet.Drop.Superlevel.Frame.identities
#check PLaplace.Dirichlet.Drop.Superlevel.logarithmic
#print axioms PLaplace.Dirichlet.Drop.Superlevel.logarithmic
#check PLaplace.Dirichlet.Drop.Superlevel.shifted
#print axioms PLaplace.Dirichlet.Drop.Superlevel.shifted


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`ContinuationSpeed,
    `ContinuationPairs,
    `ContinuationEnvelope,
    `ContinuationBand,
    `ContinuationRegular,
    `ContinuationShift,
    `ContinuationPatch,
    `ContinuationSharp,
    `ContinuationUniform,
    `ExpandingComparison,
    `ExpandingGap,
    `PerturbWindow,
    `NormalizedLimit,
    `LocalDropTest,
    `LocalDropBound,
    `LocalDropEstimate]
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
