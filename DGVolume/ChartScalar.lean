module

public import PLaplaceApplications

@[expose] public section

/-! # Scalar and tangent coordinates at a regular point

Boundarylessness turns the relative inverse chart derivative into an
ordinary derivative. Its invertibility gives positivity of the metric in
the chart. The differential of a scalar function in the same coordinates
detects precisely the vanishing of its Riemannian gradient.
-/

noncomputable section
namespace PLaplace.Normal

open Bundle Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
theorem chart_tangent_invertible (x : M) :
    (mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm (extChartAt I x x)).IsInvertible := by
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (mem_extChartAt_target x)
  rw [ModelWithCorners.Boundaryless.range_eq_univ,mfderivWithin_univ] at h
  exact h

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
theorem chart_tangent_pos (x : M) :
    let z := extChartAt I x x
    ∀ v : E, v ≠ 0 →
      0 < ⟪mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm z v,
        mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm z v⟫_ℝ := by
  obtain ⟨L,hL⟩ := chart_tangent_invertible I x
  dsimp only
  intro v hv
  apply real_inner_self_pos.mpr
  rw [← hL]
  exact fun he => hv (L.injective (he.trans (map_zero L).symm))

variable [FiniteDimensional ℝ E]

theorem chart_scalar_regular (x : M) (V : M → ℝ) (hreg : mgradient I V x ≠ 0) :
    fderiv ℝ (V ∘ (extChartAt I x).symm) (extChartAt I x x) ≠ 0 := by
  intro he
  apply hreg
  apply mgradient_eq_zero_iff.mpr
  rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
  exact he

theorem chart_scalar (x : M) (V : M → ℝ) (hV : ContMDiffAt I 𝓘(ℝ) 3 V x)
    (hreg : mgradient I V x ≠ 0) :
    let z := extChartAt I x x
    ContDiffAt ℝ 3 (V ∘ (extChartAt I x).symm) z ∧
    fderiv ℝ (V ∘ (extChartAt I x).symm) z ≠ 0 ∧
    ∀ v : E, v ≠ 0 →
      0 < ⟪mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm z v,
        mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm z v⟫_ℝ :=
  ⟨hV.contDiffAt_comp_extChartAt_symm,chart_scalar_regular x V hreg,chart_tangent_pos I x⟩

end PLaplace.Normal
