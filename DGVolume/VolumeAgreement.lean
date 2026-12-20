module

public import VolumeIdentification
public import SpectralRicci
public import RegularWeak
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.HaarBasis

/-! # Agreement of the two Riemannian measures and the weak chart formula -/

@[expose] public section
noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff ENNReal InnerProductSpace

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance agreeBorel : MeasurableSpace M := borel M
local instance agreeIsBorel : BorelSpace M := ⟨rfl⟩
local instance agreeEBorel : MeasurableSpace E := borel E
local instance agreeEIsBorel : BorelSpace E := ⟨rfl⟩

/-- The determinant of the basis change multiplies the density and
cancels the change in normalization of the Haar measure. -/
theorem chart_density_agreement (o x : M) (hx : x ∈ (chartAt H o).source) :
    TauCeti.chartVolumeDensity (I := I) o x =
      |(chartModelBasis E).det (Module.finBasis ℝ E)| *
        Chart.chartDensity (bundleMetric I M) o x := by
  let t := trivializationAt E (TangentSpace I) o
  have hxt : x ∈ t.baseSet := by simpa only [t,TangentBundle.trivializationAt_baseSet] using hx
  let A := t.symmL ℝ x
  let B : LinearMap.BilinForm ℝ E :=
    LinearMap.mk₂ ℝ (fun v w => ⟪A v,A w⟫_ℝ)
      (by intros; simp only [map_add,inner_add_left])
      (by intros; simp only [map_smul,real_inner_smul_left,smul_eq_mul])
      (by intros; simp only [map_add,inner_add_right])
      (by intros; simp only [map_smul,real_inner_smul_right,smul_eq_mul])
  let b := chartModelBasis E
  let c := Module.finBasis ℝ E
  have hb : DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
      (bundleMetric I M) o x = LinearMap.BilinForm.toMatrix b B := by
    ext i j
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply,
      bundleMetric_inner,LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hframe (i : Fin (Module.finrank ℝ E)) :
      _root_.Riemannian.Tensor.chartLocalFrame (I := I) o i x = A (c i) := by
    rw [_root_.Riemannian.Tensor.chartLocalFrame_def,
      t.localFrame_apply_of_mem_baseSet c hxt,Bundle.Trivialization.basisAt,Module.Basis.map_apply]
    change (t.linearEquivAt ℝ x hxt).symm (c i) = t.symmL ℝ x (c i)
    rw [t.symmL_apply hxt]
    rfl
  have hc : _root_.Riemannian.Tensor.chartGramMatrix (I := I) o x =
      LinearMap.BilinForm.toMatrix c B := by
    ext i j
    rw [_root_.Riemannian.Tensor.chartGramMatrix_apply,hframe,hframe,
      LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [TauCeti.chartVolumeDensity_def,hc,Chart.chartDensity,hb]
  exact B.sqrt_det_toMatrix_basis_change b c

variable [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LindelofSpace M]

variable (I M) in
set_option maxHeartbeats 650000 in
theorem volume_agreement :
    dV I M = TauCeti.riemannianVolume I M := by
  classical
  have : ProperSpace M := properSpace_of_completeSpace I
  let ρ := chartAtlasPOU I M
  let T := {α : M | (Function.support (ρ α)).Nonempty}
  have ht : T.Countable := countable_nonempty_support_of_pou ρ
  have hall : ⋃ α ∈ T, (chartAt H α).source = univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hn : ∃ α, ρ α x ≠ 0 := by
      by_contra! hzero
      have he := tsum_ofReal_pou_eq_one ρ x
      simp [hzero] at he
    obtain ⟨α,hα⟩ := hn
    exact mem_iUnion₂.mpr ⟨α,⟨x,hα⟩,chartAtlasPOU_isSubordinate I M α (subset_tsupport _ hα)⟩
  apply (MeasureTheory.Measure.ext_iff_of_biUnion_eq_univ ht hall).mpr
  intro α _
  let s := (chartAt H α).source
  have hs : IsOpen s := (chartAt H α).open_source
  have hsub : s ⊆ (chartAt H α).source := Subset.rfl
  change (riemannianVolumeMeasure I M (bundleMetric I M)).restrict s =
    (TauCeti.riemannianVolume I M).restrict s
  rw [volume_chart_restrict (bundleMetric I M) α hs.measurableSet hsub]
  refine MeasureTheory.Measure.ext_of_lintegral _ (fun F hF => ?_)
  rw [chartLocalMeasure_lintegral_U_eq_setLIntegral_image (bundleMetric I M) α
    hs hsub hF hs.measurableSet,TauCeti.setLIntegral_riemannianVolume_of_subset
      (I := I) hsub hs.measurableSet F]
  rw [Chart.modelHaar,← Module.Basis.det_smul_addHaar (chartModelBasis E) (Module.finBasis ℝ E),
    MeasureTheory.Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hs' : MeasurableSet ((extChartAt I α) '' s) := by
    change MeasurableSet ((extChartAt I α) '' (chartAt H α).source)
    rw [← extChartAt_source (I := I),(extChartAt I α).image_source_eq_target]
    exact measurableSet_extChartAt_target (I := I) α
  refine setLIntegral_congr_fun hs' ?_
  rintro _ ⟨x,hx,rfl⟩
  have hx' : x ∈ (extChartAt I α).source := by rw [extChartAt_source]; exact hx
  simp only [(extChartAt I α).left_inv hx',chart_density_agreement (I := I) α x hx,
    ENNReal.ofReal_mul (abs_nonneg _),mul_assoc]

theorem weak_chart_dV {x : M} {Ω : Set M} {u : M → ℝ} {f : ℝ → ℝ} {p : ℝ}
    (ho : IsOpen Ω) (hx : x ∈ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : SmoothWeakOn I (dV I M) Ω p u f) :
    let e := extChartAt I x
    let U := u ∘ e.symm
    let F := Regular.flux p (Regular.mass I x) (Regular.cometric I x)
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ W : Set E, IsOpen W ∧ e x ∈ W ∧ W ⊆ e.target ∧
      ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ W →
        (∫ y, fderiv ℝ ψ y (F (y,fderiv ℝ U y)) ∂μ) =
          ∫ y, Regular.mass I x y * (f (U y) * ψ y) ∂μ := by
  rw [volume_agreement I M] at hw
  exact Regular.weak_chart ho hx hu hw

end PLaplace.VolumeTransfer
end
