module

public import PLaplaceComparison.Intrinsic
public import PLaplaceComparison.GradientBound
public import PLaplaceComparison.MeasurableApprox
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-! # Measurability and finite energy of intrinsic Lipschitz tests

In a chart based at x we use the operator norm of the coordinate derivative
with the tangent metric frozen at x. Comparison in both directions gives
arbitrarily small multiplicative distortion on a neighborhood of x.
This allows Borel measurability to be obtained without a measurable
structure on the total cotangent bundle.
-/

noncomputable section
namespace PLaplace.Intrinsic
open Bundle Set Filter MeasureTheory Topology TauCeti.Manifold
open scoped Manifold ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

section Chart
variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I) in
theorem measurable_norm_mgradient (f : M → ℝ) :
    Measurable (fun y => ‖mgradient I f y‖) := by
  classical
  borelize E
  apply measurable_of_local_distortion (fun _ => norm_nonneg _)
  intro r hr x
  let e := trivializationAt E (TangentSpace I) x
  let c := extChartAt I x
  let C : M → E := c.source.piecewise c (fun _ => 0)
  have hC : Measurable C :=
    (continuousOn_extChartAt x).measurable_piecewise continuousOn_const
      (by rw [extChartAt_source]; exact (chartAt H x).open_source.measurableSet)
  let a := e.continuousLinearMapAt ℝ x
  let g := fun y => ‖(fderiv ℝ (f ∘ c.symm) (C y)) ∘L a‖
  have hm : Measurable g := by
    have h : Continuous (fun l : E →L[ℝ] ℝ => ‖l ∘L a‖) :=
      by
        have hc : Continuous (fun l : E →L[ℝ] ℝ => l ∘L a) :=
          continuous_id.clm_comp continuous_const
        exact Continuous.norm (f := fun l : E →L[ℝ] ℝ => l ∘L a) hc
    exact h.measurable.comp ((measurable_fderiv ℝ (f ∘ c.symm)).comp hC)
  refine ⟨g,hm,?_⟩
  filter_upwards [chart_source_mem_nhds H x,
    eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := I) x hr,
    eventually_norm_symmL_trivializationAt_comp_self_lt E (fun y : M ↦ TangentSpace I y) x hr]
    with y hy hu hb
  have hys : y ∈ c.source := by simpa [c,extChartAt_source] using hy
  have hc : C y = c y := piecewise_eq_of_mem _ _ _ hys
  dsimp only [g]
  rw [hc]
  by_cases hd : DifferentiableAt ℝ (f ∘ c.symm) (c y)
  · refine ⟨hu f hd,?_⟩
    have hd' := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hys hd
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy] at hd'
    have he : fderiv ℝ (f ∘ c.symm) (c y) ∘L a =
        mvfderiv I f y ∘L (e.symmL ℝ y ∘L a) := by
      ext v
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        mvfderiv_apply_eq_mfderiv_apply, hd']
      change _ = fderiv ℝ (f ∘ c.symm) (c y)
        (e.continuousLinearMapAt ℝ y (e.symmL ℝ y (a v)))
      rw [e.continuousLinearMapAt_symmL (by simpa [e] using hy)]
    rw [he, norm_mgradient_eq_norm_mvfderiv, mul_comm r]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hb.le (norm_nonneg _))
  have hn : ¬ MDifferentiableAt I 𝓘(ℝ) f y := by
    intro h
    have hmem := c.map_source hys
    have hs : ContMDiffAt 𝓘(ℝ,E) I 1 c.symm (c y) :=
      (contMDiffOn_extChartAt_symm x _ hmem).contMDiffAt (extChartAt_target_mem_nhds' hmem)
    have hf : MDifferentiableAt I 𝓘(ℝ) f (c.symm (c y)) := by rwa [c.left_inv hys]
    exact hd (mdifferentiableAt_iff_differentiableAt.mp
      (hf.comp _ (hs.mdifferentiableAt (by norm_num))))
  have hz : mgradient I f y = 0 := by
    apply mgradient_eq_zero_iff.mpr
    ext v
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_zero_of_not_mdifferentiableAt hn]
    rfl
  have hz' : ‖(0 : TangentSpace I x →L[ℝ] ℝ)‖ = 0 :=
    @norm_zero (TangentSpace I x →L[ℝ] ℝ) _
  simp [hz, fderiv_zero_of_not_differentiableAt hd,hz']

end Chart

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {η u : M → ℝ} {L : ℝ≥0} {p : ℝ} {Ω : Set M} {f : ℝ → ℝ}

variable (I) in
theorem energy_integrable (hp : 1 < p) (hη : LipschitzWith L η) (hc : HasCompactSupport η) :
    Integrable (fun x => ‖mgradient I η x‖ ^ p) (TauCeti.riemannianVolume I M) := by
  have hp₀ := zero_lt_one.trans hp
  have hm : Measurable (fun x => ‖mgradient I η x‖ ^ p) :=
    (measurable_norm_mgradient I η).pow_const p
  have hsub : Function.support (fun x => ‖mgradient I η x‖ ^ p) ⊆ tsupport η := by
    intro x hx
    by_contra hn
    have hz : mgradient I η x = 0 :=
      mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hn).mvfderiv_eq.trans
        mvfderiv_zero)
    apply hx
    simp [hz,Real.zero_rpow hp₀.ne']
  have hi : IntegrableOn (fun _ : M => (L : ℝ) ^ p) (tsupport η)
      (TauCeti.riemannianVolume I M) :=
    continuousOn_const.integrableOn_compact hc
  apply (integrableOn_iff_integrable_of_support_subset hsub).mp
  apply Integrable.mono' hi hm.aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae (hη.ae_mdifferentiableAt (I := I))] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _)
    (norm_mgradient_le_of_lipschitzOn univ_mem hη.lipschitzOnWith hx) hp₀.le

/-- The intrinsic real-integral inequality with the Lipschitz test
formulation of the weak equation. Both integrals are finite. -/
theorem lemma_2_5 (hp : 1 < p) (hΩ : IsOpen Ω) (hu : ∀ x ∈ Ω, 0 < u x)
    (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hw : Weak I Ω p u f)
    (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    (∫ x in Ω, f (u x) / u x ^ (p-1) * η x ^ p ∂TauCeti.riemannianVolume I M) ≤
      ∫ x in Ω, ‖mgradient I η x‖ ^ p ∂TauCeti.riemannianVolume I M :=
  picone_real hp hΩ hu hd hw hη ht hc hs (energy_integrable I hp hη hc).integrableOn

end PLaplace.Intrinsic
end
