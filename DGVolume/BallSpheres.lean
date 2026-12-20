module

public import SmoothResults

/-! # Nonempty metric spheres for a local positive source -/

@[expose] public section

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open scoped Manifold ContDiff

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u : M → ℝ} {p R : ℝ} {f : ℝ → ℝ}

local instance sphereTestBorel : MeasurableSpace M := borel M
local instance sphereTestIsBorel : BorelSpace M := ⟨rfl⟩

/-- If a sphere were empty, the entire connected manifold would be
contained in the smaller ball. Completeness gives compactness, making
the constant one a smooth compactly supported test. -/
theorem ball_sphere_nonempty (o : M) (_hR : 0 < R)
    (_hu : ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)))
    (hw : SmoothWeakOn I (dV I M) (ball o (2*R)) p u f)
    (hf : ∀ x ∈ ball o (2*R), 0 < f (u x))
    {r : ℝ} (hr : 0 < r) (hr' : r < 2*R) : (sphere o r).Nonempty := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : NeZero (dV I M) := volume_neZero (bundleMetric I M)
  by_contra hn
  have hd (x : M) : dist x o < r := by
    by_contra! hx
    have hc : Continuous (fun y : M => dist y o) := continuous_id.dist continuous_const
    obtain ⟨y,hy⟩ := intermediate_value_univ o x hc
      (show r ∈ Icc (dist o o) (dist x o) from ⟨by simpa only [dist_self] using hr.le,hx⟩)
    exact hn ⟨y, mem_sphere.mpr hy⟩
  have hall : ball o (2*R) = univ :=
    eq_univ_of_forall fun x => mem_ball.mpr ((hd x).trans hr')
  have hcomp : IsCompact (univ : Set M) :=
    (isCompact_closedBall o r).of_isClosed_subset isClosed_univ
      (fun x _ => mem_closedBall.mpr (hd x).le)
  rw [hall] at hw hf
  have hc : HasCompactSupport (fun _ : M => (1 : ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact hcomp (subset_univ _)
  obtain ⟨_,hi,he⟩ := hw _ contMDiff_const hc (subset_univ _)
  simp only [IntegrableOn, Measure.restrict_univ, mul_one] at hi
  simp only [Measure.restrict_univ, pairFlux, mgradient_const, Pi.zero_apply,
    inner_zero_right, mul_zero, integral_zero, mul_one] at he
  have hpos : 0 < ∫ x, f (u x) ∂dV I M := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hf x (mem_univ x)).le) hi]
    have hs : Function.support (fun x => f (u x)) = univ :=
      eq_univ_of_forall fun x => (hf x (mem_univ x)).ne'
    rw [hs]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  exact hpos.ne he

end PLaplace.VolumeTransfer
end
