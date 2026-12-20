module

public import VolumeAbsolute

/-! # Localizing the Riemannian measure on noncompact manifolds

For a sigma-compact manifold the atlas partition need not be finite.
Its nonzero terms are countable. This permits the passage from the
partition-of-unity definition to a single chart on any measurable
subset of its source.
-/

@[expose] public section

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local instance identificationBorel : MeasurableSpace M := borel M
local instance identificationIsBorel : BorelSpace M := ⟨rfl⟩

theorem volume_chart_lintegral (g : SmoothRiemannianMetric I M) (o : M)
    {F : M → ℝ≥0∞} (hF : Measurable F)
    (hs : ∀ x, x ∉ (chartAt H o).source → F x = 0) :
    ∫⁻ x, F x ∂riemannianVolumeMeasure I M g =
      ∫⁻ x, F x ∂Chart.chartLocalMeasure g o := by
  classical
  let ρ := chartAtlasPOU I M
  let ν := Chart.chartLocalMeasure g o
  let T := {α : M | (Function.support (ρ α)).Nonempty}
  have : Countable T := (countable_nonempty_support_of_pou (I := I) ρ).to_subtype
  have hρ : ρ.IsSubordinate (fun x : M => (chartAt H x).source) :=
    chartAtlasPOU_isSubordinate I M
  have hm (α : M) : Measurable (fun x : M => ENNReal.ofReal (ρ α x) * F x) :=
    (measurable_ofReal_pou_weight ρ α).mul hF
  rw [riemannianVolumeMeasure_def,riemannianMeasure_lintegral_eq (I := I) g ρ hF]
  calc
    _ = ∑' α : M, ∫⁻ x, ENNReal.ofReal (ρ α x) * F x ∂ν := by
      refine tsum_congr (fun α => ?_)
      apply chartLocalMeasure_lintegral_eq_of_support_in_overlap (I := I) g α o (hm α)
      intro x hx
      by_cases hxo : x ∈ (chartAt H o).source
      · have h0 : ρ α x = 0 := by
          by_contra hne
          exact hx ⟨hρ α (subset_tsupport _ hne),hxo⟩
        rw [h0,ENNReal.ofReal_zero,zero_mul]
      rw [hs x hxo,mul_zero]
    _ = ∑' α : T, ∫⁻ x, ENNReal.ofReal (ρ α.val x) * F x ∂ν :=
      tsum_integral_pou_eq_subtype ρ (fun _ => ν) F
    _ = ∫⁻ x, ∑' α : T, ENNReal.ofReal (ρ α.val x) * F x ∂ν :=
      (lintegral_tsum (fun α : T => (hm α.val).aemeasurable)).symm
    _ = ∫⁻ x, F x ∂ν := by
      apply lintegral_congr
      intro x
      have he : (∑' α : T, ENNReal.ofReal (ρ α.val x)) =
          ∑' α : M, ENNReal.ofReal (ρ α x) := by
        symm
        refine Riemannian.tsum_subtype_eq_of_support_subset (s := T)
          (f := fun α => ENNReal.ofReal (ρ α x)) ?_
        intro α hα
        refine ⟨x,?_⟩
        intro hzero
        exact hα ((congrArg ENNReal.ofReal hzero).trans ENNReal.ofReal_zero)
      rw [ENNReal.tsum_mul_right,he,tsum_ofReal_pou_eq_one ρ x,one_mul]

/-- Equality of measures on a chart, hence usable for signed and
vector-valued integrals as well as nonnegative integrands. -/
theorem volume_chart_restrict (g : SmoothRiemannianMetric I M) (o : M)
    {s : Set M} (hs : MeasurableSet s) (hsub : s ⊆ (chartAt H o).source) :
    (riemannianVolumeMeasure I M g).restrict s =
      (Chart.chartLocalMeasure g o).restrict s := by
  refine MeasureTheory.Measure.ext_of_lintegral _ (fun F hF => ?_)
  rw [← lintegral_indicator hs,← lintegral_indicator hs]
  exact volume_chart_lintegral g o (hF.indicator hs)
    (fun x hx => Set.indicator_of_notMem (fun hy => hx (hsub hy)) F)

end PLaplace.VolumeTransfer
end
