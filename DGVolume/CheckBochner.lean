module

import all AdaptedBasis
import all InverseMetric
import all NormalMap
import all MetricJet
import all MetricPullback
import all NormalCoordinates
import all ChartMetric
import all ChartScalar
import all ChartInner
import all CoordinateRicci
import all AdaptedValue
import all RiemannianFrame
import all RiemannianBochner
import Lean.Util.CollectAxioms

#print PLaplace.Normal.Represents
#print PLaplace.Normal.LocalData.coordinateRicci
#print PLaplace.Normal.LocalData.BochnerAt

#check PLaplace.Normal.chart_metric
#print axioms PLaplace.Normal.chart_metric
#check PLaplace.Normal.exists_adapted_basis
#print axioms PLaplace.Normal.exists_adapted_basis
#check PLaplace.Normal.normal_coordinates
#print axioms PLaplace.Normal.normal_coordinates
#check PLaplace.Normal.LocalData.coordinateRicci_eq_ric00
#print axioms PLaplace.Normal.LocalData.coordinateRicci_eq_ric00
#check PLaplace.Normal.regular_frame
#print axioms PLaplace.Normal.regular_frame
#check PLaplace.Normal.lemma_2_1_manifold
#print axioms PLaplace.Normal.lemma_2_1_manifold


/- The proof dependencies of every theorem, definition and opaque
declaration in these modules must stay within the three standard axioms.
The local modules use full imports for the audit, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let required : List Name := [`AdaptedBasis,
    `InverseMetric,
    `NormalMap,
    `MetricJet,
    `MetricPullback,
    `NormalCoordinates,
    `ChartMetric,
    `ChartScalar,
    `ChartInner,
    `CoordinateRicci,
    `AdaptedValue,
    `RiemannianFrame,
    `RiemannianBochner]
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
