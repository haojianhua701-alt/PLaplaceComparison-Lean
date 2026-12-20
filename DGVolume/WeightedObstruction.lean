module

public import ExponentialPair

@[expose] public section

/-!
# Nonexistence for sources bounded below by a positive constant

Fix a radial exponential with finite p-mass. Its mass is still finite
and strictly positive after multiplication by exp(-a u), for every
positive a. Testing the equation gives an upper bound for a lower
bound of the source which tends to zero as a tends to infinity.
-/

noncomputable section
namespace PLaplace.VolumeTransfer

open Bundle Set Filter Topology MeasureTheory TauCeti.Manifold PLaplace.Spectral PLaplace.Intrinsic
open scoped Manifold ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [CompleteSpace M] {u : M → ℝ} {γ p a D c : ℝ} {f : ℝ → ℝ}
  {ν : Measure M} [IsLocallyFiniteMeasure ν] [NeZero ν]

theorem lower_source_test (o : M) (hac : ν ≪ TauCeti.riemannianVolume I M)
    (hp : 1 < p) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : WeakOn I ν univ p u f)
    (hf : ∀ x, c ≤ f (u x)) (hγ : 0 < γ)
    (hi : Integrable (fun x => Real.exp (-(γ * p) * dist x o)) ν)
    (ha : 0 < a) :
    c ≤ ((p-1)/a) ^ (p-1) * γ ^ p := by
  have : ProperSpace M := properSpace_of_completeSpace I
  let w := fun x => Real.exp (-a * u x)
  let g := fun x => Real.exp (-(γ * p) * dist x o)
  have hwc : Continuous w := (continuous_const.mul hd.continuous).rexp
  have hwp (x : M) : 0 < w x := Real.exp_pos _
  have hwl (x : M) : w x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hu x).le)
  have hgi : Integrable (fun x => w x * g x) ν := by
    apply Integrable.mono' hi (hwc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    refine Eventually.of_forall fun x => ?_
    change ‖w x * g x‖ ≤ g x
    rw [Real.norm_of_nonneg (mul_nonneg (hwp x).le (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hwl x)
  have hpos : 0 < ∫ x, w x * g x ∂ν := by
    have h (x : M) : 0 < w x * g x := mul_pos (hwp x) (Real.exp_pos _)
    rw [integral_pos_iff_support_of_nonneg (fun x => (h x).le) hgi]
    have hs : Function.support (fun x => w x * g x) = univ :=
      eq_univ_of_forall fun x => (h x).ne'
    rw [hs]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  let η := cutoff (dist · o) γ
  have hp' := zero_lt_one.trans hp
  have he (x : M) : g x = Real.exp (-γ * dist x o) ^ p := by
    unfold g
    rw [← Real.exp_mul,show -(γ * p) * dist x o = -γ * dist x o * p by ring]
  have hlim : Tendsto (fun n => ∫ x, w x * (η n x) ^ p ∂ν)
      atTop (𝓝 (∫ x, w x * g x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ hgi ?_ ?_
    · intro n
      exact (hwc.mul ((radial_cutoff_lipschitz o hγ n).continuous.rpow_const
        (p := p) (fun _ => Or.inr hp'.le))).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (hwp x).le
        (Real.rpow_nonneg (cutoff_nonneg _ _ _ _) _)),he]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (cutoff_nonneg _ _ _ _) (cutoff_le _ _ _ _) hp'.le) (hwp x).le
    · refine Eventually.of_forall fun x => ?_
      rw [he]
      exact ((cutoff_limit (dist · o) hγ x).rpow_const (Or.inr hp'.le)).const_mul _
  apply (mul_le_mul_iff_left₀ hpos).mp
  apply le_of_tendsto (hlim.const_mul c)
  refine Eventually.of_forall fun n => ?_
  have hL := radial_cutoff_lipschitz o hγ n
  have hc : HasCompactSupport (η n) :=
    cutoff_compact (r := (dist · o)) (fun R => isCompact_closedBall o R) hγ n
  refine (exponential_estimate hac hp ha hu hd hw hf hL (cutoff_nonneg _ _ _) hc).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (div_nonneg (sub_pos.mpr hp).le ha.le) _)
  rw [← integral_const_mul]
  apply integral_mono_ae (weighted_energy_finite hac hp ha hu hd hL hc) (hgi.const_mul (γ ^ p))
  filter_upwards [hac.ae_le (hL.ae_mdifferentiableAt (I := I))] with x hx
  change w x * ‖mgradient I (η n) x‖ ^ p ≤ γ ^ p * (w x * g x)
  rw [mul_left_comm,he,← Real.mul_rpow hγ.le (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (radial_cutoff_gradient o hγ n x hx) hp'.le) (hwp x).le

theorem no_positive_lower_bound (o : M) (hac : ν ≪ TauCeti.riemannianVolume I M)
    (hp : 1 < p) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : WeakOn I ν univ p u f)
    (hD : 0 ≤ D) (hv : VolumeGrowth ν (dist · o) D)
    (hf : ∀ x, c ≤ f (u x)) : c ≤ 0 := by
  have : ProperSpace M := properSpace_of_completeSpace I
  let γ := D/p + 1
  have hp' := zero_lt_one.trans hp
  have hγ : 0 < γ := add_pos_of_nonneg_of_pos (div_nonneg hD hp'.le) one_pos
  have hdγ : D < γ * p := (div_lt_iff₀ hp').mp (lt_add_one _)
  have hr : Continuous (dist · o) := (LipschitzWith.dist_left o).continuous
  have hi := integrable_exp hr (fun _ => dist_nonneg) (fun R => isCompact_closedBall o R)
    hv hD hdγ
  have hz : Tendsto (fun a : ℝ => (p-1) / a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim := (hz.rpow_const (p := p-1) (Or.inr (sub_pos.mpr hp).le)).mul_const (γ ^ p)
  rw [Real.zero_rpow (sub_pos.mpr hp).ne', zero_mul] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  exact lower_source_test o hac hp hu hd hw hf hγ hi ha

end PLaplace.VolumeTransfer
end
