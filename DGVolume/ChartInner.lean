module

public import ChartScalar

@[expose] public section

/-! # Inner products and scalar differentials at the chart center -/

noncomputable section
namespace PLaplace.Normal

open Bundle Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In the preferred chart the inverse coordinate derivative at its
center acts as the identity on the underlying model vectors. -/
theorem chart_tangent_vector (x : M) (v : E) :
    let z := extChartAt I x x
    mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm z v =
      (show TangentSpace I ((extChartAt I x).symm z) from v) := by
  have h := mfderivWithin_range_extChartAt_symm (I := I) (x := x)
  rw [ModelWithCorners.Boundaryless.range_eq_univ,mfderivWithin_univ] at h
  exact DFunLike.congr_fun h v

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The inner product here is taken in the actual tangent fiber. -/
theorem chart_inner (x : M) (v w : E) :
    let z := extChartAt I x x
    ⟪mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm z v,
      mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm z w⟫_ℝ =
    ⟪(show TangentSpace I x from v), (show TangentSpace I x from w)⟫_ℝ := by
  let g := fun y : M => ⟪(show TangentSpace I y from v), (show TangentSpace I y from w)⟫_ℝ
  dsimp only
  rw [chart_tangent_vector I x v,chart_tangent_vector I x w]
  exact congrArg g ((extChartAt I x).left_inv (mem_extChartAt_source x))

variable [FiniteDimensional ℝ E]

/-- Coordinate directional derivatives are the pairings with the
Riemannian gradient in the tangent fiber at the base point. -/
theorem chart_gradient_pair (x : M) (V : M → ℝ) (v : E) :
    let z := extChartAt I x x
    fderiv ℝ (V ∘ (extChartAt I x).symm) z v =
      ⟪mgradient I V x, (show TangentSpace I x from v)⟫_ℝ := by
  have h := TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm (I := I) (f := V) (x := x)
  exact (DFunLike.congr_fun h v).symm.trans
    (inner_mgradient (I := I) (f := V) (x := x) v).symm

end PLaplace.Normal
