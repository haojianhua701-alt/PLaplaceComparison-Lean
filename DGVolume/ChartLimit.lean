module

public import PLaplaceApplications

@[expose] public section

/-! # Passing from Euclidean derivatives to covectors on the manifold -/

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Set Filter MeasureTheory Topology TauCeti.Manifold PLaplace.Intrinsic
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] {ν : Measure M} {Ω : Set M}
  {p : ℝ} {u φ ψ : M → ℝ} {f : ℝ → ℝ}

variable [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem chart_differential {x y : M} (hy : y ∈ (extChartAt I x).source)
    {ξ : E → ℝ} (he : EqOn φ (ξ ∘ extChartAt I x) (extChartAt I x).source)
    (hd : DifferentiableAt ℝ ξ (extChartAt I x y)) :
    MDifferentiableAt I 𝓘(ℝ) φ y ∧
      ∀ v : TangentSpace I y, mvfderiv I φ y v =
        fderiv ℝ ξ (extChartAt I x y) (mvfderiv I (extChartAt I x) y v) := by
  have he' : φ =ᶠ[𝓝 y] ξ ∘ extChartAt I x := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
    exact he hz
  have hc : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I x) y :=
    mdifferentiableAt_extChartAt (by simpa using hy)
  refine ⟨(hd.mdifferentiableAt.comp y hc).congr_of_eventuallyEq he',fun v => ?_⟩
  rw [he'.mvfderiv_eq]
  exact TauCeti.mvfderiv_comp_apply_of_differentiableAt hd hc v

variable [MeasurableSpace E] [BorelSpace E]

/-- The exceptional set on one patch is pulled back using equivalence
of chart null sets with Riemannian null sets on the chart source. -/
theorem ae_chart_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    (hac : ν ≪ TauCeti.riemannianVolume I M)
    {x : M} {K : Set M} (hk : K ⊆ (extChartAt I x).source)
    {ξ : E → ℝ} {F : ℕ → E → ℝ} {w : ℕ → M → ℝ}
    (hs : tsupport φ ⊆ K) (he : EqOn φ (ξ ∘ extChartAt I x) (extChartAt I x).source)
    (hs' : ∀ j, tsupport (w j) ⊆ K)
    (he' : ∀ j, EqOn (w j) (F j ∘ extChartAt I x) (extChartAt I x).source)
    (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (ha : ∀ᵐ z ∂μ, DifferentiableAt ℝ ξ z ∧
      ∀ v : E, Tendsto (fun j => fderiv ℝ (F j) z v) atTop (𝓝 (fderiv ℝ ξ z v))) :
    ∀ᵐ y ∂ν, MDifferentiableAt I 𝓘(ℝ) φ y ∧
      ∀ v : TangentSpace I y, Tendsto (fun j => mvfderiv I (w j) y v) atTop
        (𝓝 (mvfderiv I φ y v)) := by
  let P := fun z => DifferentiableAt ℝ ξ z ∧
    ∀ v : E, Tendsto (fun j => fderiv ℝ (F j) z v) atTop (𝓝 (fderiv ℝ ξ z v))
  let N := {y : M | y ∈ K ∧ ¬P (extChartAt I x y)}
  have hN : TauCeti.riemannianVolume I M N = 0 := by
    rw [TauCeti.riemannianVolume_eq_zero_iff_image_of_subset
      (show N ⊆ (extChartAt I x).source from fun _ h => hk h.1) μ]
    apply measure_mono_null _ (ae_iff.mp ha)
    rintro _ ⟨y,hy,rfl⟩
    exact hy.2
  have hne : ∀ᵐ y ∂ν, y ∉ N := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hac hN
  filter_upwards [hne] with y hy
  by_cases hy' : y ∈ K
  · have hp : P (extChartAt I x y) := Classical.byContradiction fun h => hy ⟨hy',h⟩
    obtain ⟨hd,hv⟩ := chart_differential (hk hy') he hp.1
    refine ⟨hd,fun v => ?_⟩
    rw [hv]
    apply (hp.2 (mvfderiv I (extChartAt I x) y v)).congr'
    exact Eventually.of_forall fun j => ((chart_differential (hk hy') (he' j)
      ((hF j).differentiable (by simp) _)).2 v).symm
  have h0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy' (hs h))
  have h1 (j : ℕ) := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy' (hs' j h))
  refine ⟨MDifferentiableAt.congr_of_eventuallyEq mdifferentiableAt_const h0,fun v => ?_⟩
  have heq (j : ℕ) : mvfderiv I (w j) y = mvfderiv I φ y :=
    ((h1 j).trans h0.symm).mvfderiv_eq
  simp only [heq]
  exact tendsto_const_nhds

end PLaplace.VolumeTransfer
end
