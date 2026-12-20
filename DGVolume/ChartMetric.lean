module

public import PLaplaceApplications

/-!
# The metric in a manifold chart

The chart metric is the pullback of the Riemannian inner product under
the differential of the inverse chart. Finite-dimensional expansion in
the two arguments upgrades scalar smoothness to smoothness of the
bilinear form in the operator norm.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Normal
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology InnerProductSpace

private theorem smooth_linear_family {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : E} {U : E → E →L[ℝ] F}
    (hu : ∀ v : E, ContDiffAt ℝ 2 (fun y => U y v) z) :
    ContDiffAt ℝ 2 U z := by
  let b := Module.finBasis ℝ E
  let P := fun i => ContinuousLinearMap.smulRightL ℝ E F (b.coord i).toContinuousLinearMap
  have he : U = fun y => ∑ i, P i (U y (b i)) := by
    funext y
    ext v
    simp only [sum_apply]
    change U y v = ∑ i, b.repr v i • U y (b i)
    have h := congrArg (U y) (b.sum_repr v)
    rw [map_sum] at h
    simpa only [map_smul] using h.symm
  rw [he]
  exact ContDiffAt.sum fun i _ => (P i).contDiff.contDiffAt.comp z (hu (b i))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pull the Riemannian metric back to the model space near the chart centre. -/
theorem chart_metric (x : M) :
    ∃ B : E → E →L[ℝ] E →L[ℝ] ℝ,
      ContDiffAt ℝ 2 B (extChartAt I x x) ∧
      ∀ᶠ y in 𝓝 (extChartAt I x x), ∀ v w : E,
        B y v w = ⟪mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm y v,
          mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm y w⟫_ℝ := by
  let e := extChartAt I x
  let D : ∀ y : E, E →L[ℝ] TangentSpace I (e.symm y) :=
    fun y => mfderiv 𝓘(ℝ,E) I e.symm y
  let B : E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun y => (innerSL ℝ).bilinearComp (D y) (D y)
  refine ⟨B, ?_, .of_forall fun _ _ _ => rfl⟩
  have he : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target := contMDiffOn_extChartAt_symm x
  have ho : IsOpen e.target := isOpen_extChartAt_target x
  apply smooth_linear_family
  intro v
  apply smooth_linear_family
  intro w
  exact (he.contDiffOn_inner_mfderiv (m := 2) (by simp) ho v w).contDiffAt
    (ho.mem_nhds (mem_extChartAt_target x))

end PLaplace.Normal
end
