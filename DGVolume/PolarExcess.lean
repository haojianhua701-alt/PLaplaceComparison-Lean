module

public import RayComparison
public import PolarRatio
public import SpectralRicci

/-! # The polar side of the comparison on a metric ball -/

@[expose] public section

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.Existence PLaplace.WeakRay PLaplace.PolarIntegral
open scoped Manifold ContDiff ENNReal NNReal Interval

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u G : M → ℝ} {Ω : Set M} {K p R : ℝ} {f h : ℝ → ℝ}

local instance polarBallBorel : MeasurableSpace M := borel M
local instance polarBallIsBorel : BorelSpace M := ⟨rfl⟩

local instance pbModelBorel : MeasurableSpace E := borel E
local instance pbModelIsBorel : BorelSpace E := ⟨rfl⟩

/-- Restrict to the open radius interval before applying Jacobi comparison.
Only the local Ricci bound on the given ball is used. -/
theorem polar_excess (o : M) (hn : 2 ≤ Module.finrank ℝ E)
    (hp : 1 < p) (hk : 0 ≤ K) (hR : 0 < R)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hh : ContinuousOn h (Icc 0 R)) (hnn : ∀ t ∈ Icc 0 R, 0 ≤ h t)
    (hΩ : IsOpen Ω) (hsub : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (b δ : ℝ) (hG : ContinuousOn G (closedBall o R))
    (heq : ∀ x, let r := dist x o
                 let w := max (b - δ * barrier (Module.finrank ℝ E - 1) p K h r - u x) 0
                 let v := speed (Module.finrank ℝ E - 1) p (weight K) h r
                 G x = h r * w ^ 2 - 2 * w * v ^ (p-1) * (δ * v - ‖mgradient I u x‖)) :
    0 ≤ ∫ x in ball o R, G x ∂dV I M := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsLocallyFiniteMeasure (dV I M) := volume_locallyFinite (bundleMetric I M)
  let m := Module.finrank ℝ E - 1
  let g := bundleMetric I M
  have hg : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g :=
    bundleMetric_isMetricNorm
  have hi : IntegrableOn G (ball o R) (dV I M) :=
    (hG.integrableOn_compact (isCompact_closedBall o R)).mono_set ball_subset_closedBall
  refine le_of_le_of_eq ?_ (ball_integral_polar g hg o hR hi).symm
  refine integral_nonneg fun θ => ?_
  have hθ := mem_sphere_zero_iff_norm.mp θ.2
  let s := radii g hg o θ.1
  let D := fun t : ℝ => t ^ m * normalDensity g hg o (t • θ.1)
  let γ := fun t : ℝ => normalExp g hg o (t • θ.1)
  let L := fun t => D t * G (γ t)
  have he : EqOn ((s ∩ Iio R).indicator L) (s.indicator L) (uIoo (0:ℝ) R) := by
    rw [uIoo_of_lt hR]
    intro t ht
    by_cases ht' : t ∈ s
    · rw [indicator_of_mem (show t ∈ s ∩ Iio R from ⟨ht',ht.2⟩),indicator_of_mem ht']
    rw [indicator_of_notMem (show t ∉ s ∩ Iio R from fun h' => ht' h'.1),
      indicator_of_notMem ht']
  change 0 ≤ ∫ t in (0:ℝ)..R, s.indicator L t
  rw [← intervalIntegral.integral_congr_uIoo he]
  rw [← riemannian_ball_eq (I := I) o hR] at hRic
  obtain ⟨hs,hD,hm,hl⟩ := polar_ratio_on g hg o θ.1 hθ (by omega) hk hRic
  obtain ⟨hγ,hv,hd,heq'⟩ := normalExp_ray g hg o θ.1 hθ
  exact ray_comparison hp hk hR hs hD hm hl hh hnn hγ hv hd
    (fun t ht => heq' t ht.1) hΩ hsub hu b δ hG heq

end PLaplace.VolumeTransfer
end
