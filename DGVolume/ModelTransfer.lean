module

public import PLaplaceApplications
public import DifferentialGeometry.Geometry.Comparison.Volume.Model.Defs

@[expose] public section

/-!
The comparison in DifferentialGeometry uses open balls and a sectional
curvature parameter. The spectral argument uses real volumes of closed
balls and K ≥ 0. This file relates the two conventions. It does not
derive the geometric volume estimate or identify the volume measures.
-/

namespace PLaplace.VolumeTransfer
open Bundle Set Filter Topology MeasureTheory Manifold Existence
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open scoped ContDiff ENNReal Manifold

variable {K : ℝ} {m : ℕ}

theorem model_radius (hk : 0 ≤ K) (t : ℝ) :
    modelRadius (-(K ^ 2)) t = weight K t := by
  rcases hk.eq_or_lt with h|h
  · subst K
    simp [modelRadius]
  · have hs := sq_pos_of_pos h
    rw [modelRadius, ite_eq_right (not_lt.mpr (neg_nonpos.mpr hs.le)), ite_eq_right (neg_ne_zero.mpr hs.ne'),
      neg_neg, Real.sqrt_sq h.le, weight_hyperbolic h]
    rfl

theorem model_volume (hk : 0 ≤ K) (m : ℕ) (r : ℝ) :
    modelVolume (-(K ^ 2)) (m+1) r =
      ((m+1 : ℕ) : ℝ) * euclideanUnitBallVolume (m+1) *
        ∫ t in (0 : ℝ)..r, weight K t ^ m := by
  simp only [modelVolume, modelArea, Nat.add_sub_cancel, model_radius hk,
    intervalIntegral.integral_const_mul]

theorem model_coefficient (m : ℕ) :
    0 ≤ ((m+1 : ℕ) : ℝ) * euclideanUnitBallVolume (m+1) := by
  have h : 0 < ((m+1 : ℕ) : ℝ) / 2 + 1 := by positivity
  unfold euclideanUnitBallVolume
  exact mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.Gamma_pos_of_pos h).le)

/-- Right limits transfer the open-ball estimate. No assumption on
the measure of distance spheres is used. -/
theorem closed_volume {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (o : X) (μ : Measure X) (hk : 0 ≤ K)
    (hv : ∀ r > 0, μ (Metric.ball o r) ≤ ENNReal.ofReal (modelVolume (-(K^2)) (m+1) r))
    (R : ℝ) (hR : 0 < R) :
    μ.real (Metric.closedBall o R) ≤
      ((m+1 : ℕ) : ℝ) * euclideanUnitBallVolume (m+1) *
        ∫ t in (0 : ℝ)..R, weight K t ^ m := by
  have hc := (weight_cont K).pow m
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 R)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht := (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun r => ∫ t in (0:ℝ)..r, weight K t ^ m) (𝓝[>] R)
      (𝓝 (∫ t in (0:ℝ)..R, weight K t ^ m)))
  apply ge_of_tendsto (ht.const_mul
    (((m+1 : ℕ) : ℝ) * euclideanUnitBallVolume (m+1)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : R < r := hr
  have hl := (measure_mono (Metric.closedBall_subset_ball h)).trans (hv r (hR.trans h))
  rw [model_volume hk] at hl
  have hi : 0 ≤ ∫ t in (0 : ℝ)..r, weight K t ^ m := by
    apply intervalIntegral.integral_nonneg (hR.trans h).le
    intro t ht'
    rcases ht'.1.eq_or_lt with h0|h0
    · rw [← h0,weight_zero]
      exact pow_nonneg le_rfl _
    exact pow_nonneg (weight_pos K hk t h0).le _
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (model_coefficient m) hi))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [CompleteSpace M] {u : M → ℝ} {p : ℝ} {f : ℝ → ℝ}

/-- Spectral estimate assuming open-ball comparison for the same measure
that occurs in the original weak equation. -/
theorem spectral_of_open_model (o : M) (hp : 1 < p)
    (hf : ∀ s : ℝ, 0 < s → 0 < f s) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : Intrinsic.Weak I univ p u f)
    (hk : 0 ≤ K)
    (hv : ∀ r > 0, TauCeti.riemannianVolume I M
        {x | riemannianEDist I o x < ENNReal.ofReal r} ≤
      ENNReal.ofReal (modelVolume (-(K^2)) (m+1) r)) :
    sInf ((fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0) ≤ ((m : ℝ) * K / p) ^ p := by
  refine Intrinsic.manifold_spectral_of_model o hp hf hu hd hw hk (model_coefficient m)
    (closed_volume o _ hk ?_)
  intro r hr
  refine (measure_mono ?_).trans (hv r hr)
  intro x hx
  change riemannianEDist I o x < ENNReal.ofReal r
  rw [← IsRiemannianManifold.out, edist_dist]
  exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr ((dist_comm o x).trans_lt (Metric.mem_ball.mp hx))

end PLaplace.VolumeTransfer
