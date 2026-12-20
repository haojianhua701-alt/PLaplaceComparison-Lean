module

public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromov
public import TauCeti.Geometry.Manifold.Riemannian.Basic

@[expose] public section

/-!
The smooth tangent bundle metric and the open-ball Bishop–Gromov bound.
The curvature parameter is −K², so the geometric inequalities hold for every
real K. The measure throughout is the volume measure of DifferentialGeometry.
-/

namespace PLaplace.VolumeTransfer

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Volume
open scoped ContDiff ENNReal Manifold

noncomputable section

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem isMetricNorm_of_inner (g : SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (v w : TangentSpace I x), g.inner x v w = inner ℝ v w) :
    IsMetricNorm g := by
  intro x v
  rw [← ofReal_norm, norm_eq_sqrt_real_inner, hg]

section

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The smooth metric representing the given tangent bundle inner product. -/
def bundleMetric : SmoothRiemannianMetric I M :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

@[simp] theorem bundleMetric_inner (x : M) (v w : TangentSpace I x) :
    (bundleMetric I M).inner x v w = inner ℝ v w :=
  Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x) x v w

theorem bundleMetric_isMetricNorm : IsMetricNorm (bundleMetric I M) :=
  isMetricNorm_of_inner _ bundleMetric_inner

end

variable [IsRiemannianManifold I M]

omit [IsManifold I ∞ M] in
theorem riemannian_ball_eq (o : M) {r : ℝ} (hr : 0 < r) :
    {x : M | riemannianEDist I o x < ENNReal.ofReal r} = Metric.ball o r := by
  ext x
  rw [mem_ofPred_eq, ← IsRiemannianManifold.out, edist_dist,
    ENNReal.ofReal_lt_ofReal_iff hr, dist_comm, Metric.mem_ball]

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  {K : ℝ}

/-- Local Ricci control on the metric ball suffices for the estimate at its radius. -/
theorem dg_ball_volume_le (g : SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (v w : TangentSpace I x), g.inner x v w = inner ℝ v w)
    (o : M) {r : ℝ} (hr : 0 < r)
    (hRic : BonnetMyers.ricciBoundedBelowOn g (Metric.ball o r)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2)))) :
    riemannianVolumeMeasure I M g (Metric.ball o r) ≤
      ENNReal.ofReal (Model.modelVolume (-(K^2)) (Module.finrank ℝ E - 1 + 1) r) := by
  have hnorm := isMetricNorm_of_inner g hg
  let _ := hnorm.isContinuousRiemannianBundle
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  rw [← riemannian_ball_eq (I := I) o hr] at hRic ⊢
  rw [Nat.sub_add_cancel hn]
  exact localBishopGromov_absolute_upper g hnorm o (-(K^2))
    ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr⟩ hRic hr
    (by rw [bishopGromovRadius_of_nonpos (neg_nonpos.mpr (sq_nonneg K))])

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Global Ricci control gives simultaneous comparison on all open balls. -/
theorem dg_open_model (o : M)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2)))) :
    ∀ r > 0, riemannianVolumeMeasure I M (bundleMetric I M)
        {x : M | riemannianEDist I o x < ENNReal.ofReal r} ≤
      ENNReal.ofReal (Model.modelVolume (-(K^2)) (Module.finrank ℝ E - 1 + 1) r) := by
  intro r hr
  rw [riemannian_ball_eq (I := I) o hr]
  exact dg_ball_volume_le _ bundleMetric_inner o hr
    (BonnetMyers.ricciBoundedBelowOn_of_global hRic)

end

end PLaplace.VolumeTransfer
