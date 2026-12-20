module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Transfer of almost-everywhere statements to the comparison volume

The geometric ball comparison uses the measure assembled from a partition of unity.
For Rademacher's theorem it suffices to show that chartwise Haar-null sets have zero
measure for this construction. No identification of the two volume densities is needed.
-/

@[expose] public section

noncomputable section

namespace PLaplace.VolumeTransfer

open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local instance modelMeasurableSpace : MeasurableSpace E := borel E
local instance modelBorelSpace : BorelSpace E := ⟨rfl⟩
local instance manifoldMeasurableSpace : MeasurableSpace M := borel M
local instance manifoldBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Local finiteness of the volume used in Bishop--Gromov comparison. -/
theorem volume_locallyFinite (g : SmoothRiemannianMetric I M) :
    IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isLocallyFiniteMeasure g

/-- A nonempty manifold has nonzero comparison volume. -/
theorem volume_neZero [Nonempty M] (g : SmoothRiemannianMetric I M) :
    NeZero (riemannianVolumeMeasure I M g) := by
  let _ := riemannianVolumeMeasure_isOpenPosMeasure g
  infer_instance

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Almost-everywhere statements for the continuous Riemannian bundle transfer
to the partition-of-unity volume of any smooth Riemannian metric. -/
theorem volume_absolutelyContinuous (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure I M g ≪ TauCeti.riemannianVolume I M := by
  rw [riemannianVolumeMeasure_def, riemannianMeasure_def]
  apply Measure.absolutelyContinuous_sum_left
  intro α
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  rw [Chart.chartLocalMeasure_def]
  have hf := aemeasurable_extChartAt_symm_restrict_target (I := I) α
  refine ((withDensity_absolutelyContinuous _ _).map_of_aemeasurable hf).trans ?_
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hs0
  rw [Measure.map_apply_of_aemeasurable hf hs,
    Measure.restrict_apply' (measurableSet_extChartAt_target (I := I) α)]
  have hz := (TauCeti.isNullSet_iff_riemannianVolume_eq_zero (I := I) (s := s)).2 hs0
  refine measure_mono_null ?_ (hz.chartwise α Chart.modelHaar)
  rintro y ⟨hy, hyt⟩
  exact ⟨(extChartAt I α).symm y, ⟨hy, (extChartAt I α).map_target hyt⟩,
    (extChartAt I α).right_inv hyt⟩

end PLaplace.VolumeTransfer
