module

public import PolarExcess
public import ExcessTest
public import StrictBall

/-! # The ball comparison with a continuous nonnegative radial minorant

The curvature bound is local. The support of the square of the positive
part is separated from the boundary by the strict boundary inequality.
All source, gradient and polar integrals use the same metric volume.
-/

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

local instance dropBallBorel : MeasurableSpace M := borel M
local instance dropBallIsBorel : BorelSpace M := ⟨rfl⟩

/-- Lemma 2.6 with the actual, unnormalized iterated integral.
The zero-curvature case is included. -/
theorem lemma_2_6 (o : M) (hn : 2 ≤ Module.finrank ℝ E)
    (hp : 1 < p) (hk : 0 ≤ K) (hR : 0 < R)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hh : ContinuousOn h (Icc 0 R)) (hnn : ∀ t ∈ Icc 0 R, 0 ≤ h t)
    (hΩ : IsOpen Ω) (hsub : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : WeakOn I (dV I M) Ω p u f)
    (hf : ∀ x ∈ ball o R, 0 < f (u x))
    (hle : ∀ x ∈ ball o R, h (dist x o) ≤ f (u x))
    (hs : (sphere o R).Nonempty) :
    (∫ t in (0:ℝ)..R, (∫ s in (0:ℝ)..t,
        (weight K s / weight K t) ^ (Module.finrank ℝ E - 1) * h s) ^ (1 / (p - 1))) ≤
      u o - sInf (u '' sphere o R) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsLocallyFiniteMeasure (dV I M) := volume_locallyFinite (bundleMetric I M)
  have : (dV I M).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (bundleMetric I M)
  let m := Module.finrank ℝ E - 1
  let v := speed m p (weight K) h
  let J := barrier m p K h
  obtain ⟨hv,_,hnv,hJ,hzero,_,_⟩ := barrier_spec m hp hk hR hh hnn
  have huc := hu.continuousOn.mono hsub
  rw [← barrier_eq_double_integral]
  refine StrictBall.drop hs (huc.mono sphere_subset_closedBall) hzero ?_
  intro δ hδ b hb
  let w := excess o b δ J u
  let G := excessFlux I o p b δ J v u
  let H := fun x => h (dist x o)
  have hw' : ContinuousOn w (closedBall o R) := continuousOn_excess o b δ hJ huc
  have hG : ContinuousOn G (closedBall o R) :=
    continuousOn_excessFlux o b δ hp hJ hv huc ((continuousOn_norm_mgradient hΩ hu).mono hsub)
  have hH : ContinuousOn H (closedBall o R) :=
    hh.comp ((LipschitzWith.dist_left o).continuous.continuousOn)
      (fun _ hx => ⟨dist_nonneg,mem_closedBall.mp hx⟩)
  have hH' : ContinuousOn (fun x => H x * w x ^ 2) (closedBall o R) :=
    hH.mul (hw'.pow 2)
  have hi : IntegrableOn (fun x => H x * w x ^ 2) (ball o R) (dV I M) :=
    (hH'.integrableOn_compact (isCompact_closedBall o R)).mono_set ball_subset_closedBall
  have hj : IntegrableOn G (ball o R) (dV I M) :=
    (hG.integrableOn_compact (isCompact_closedBall o R)).mono_set ball_subset_closedBall
  obtain ⟨ht,ht'⟩ := excess_estimate (ν := dV I M) o (volume_absolutelyContinuous (bundleMetric I M))
    hR hp hδ.1.le hΩ hsub hu hw hv (fun t ht => (hnv t ht).1)
      (J := J) (fun _ _ => rfl) hb
  have hein : 0 ≤ ∫ x in ball o R, (H x * w x ^ 2 - G x) ∂dV I M :=
    polar_excess o hn hp hk hR hRic hh hnn hΩ hsub hu b δ (hH'.sub hG) (fun _ => rfl)
  rw [integral_sub hi hj] at hein
  exact StrictBall.vanish_at_center (ν := dV I M) (F := fun x => f (u x)) (H := H) (w := w)
    (G := G) hR hp hδ (hw'.continuousAt (closedBall_mem_nhds o hR)) hf hle ht hi ht'
    (sub_nonneg.mp hein)

end PLaplace.VolumeTransfer
end
