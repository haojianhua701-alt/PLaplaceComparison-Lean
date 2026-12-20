module

public import AnnulusTest
public import PolarExcess

/-! # Annular comparison on a manifold, including the cut locus -/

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

local instance annCmpBorel : MeasurableSpace M := borel M
local instance annCmpIsBorel : BorelSpace M := ⟨rfl⟩

local instance annModelBorel : MeasurableSpace E := borel E
local instance annModelIsBorel : BorelSpace E := ⟨rfl⟩

variable {a : ℝ}

/-- The annular lower bound used in Lemma 3.9 and Proposition 3.11.
The minimum is taken on the actual inner metric sphere. -/
theorem annulus_comparison (o : M) (hn : 2 ≤ Module.finrank ℝ E)
    (hp : 1 < p) (hk : 0 ≤ K) (ha : 0 < a) (haR : a < R)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hΩ : IsOpen Ω) (hsub : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : WeakOn I (dV I M) Ω p u f)
    (hpos : ∀ x ∈ closedBall o R, 0 < u x)
    (hf : ∀ x ∈ ball o R, 0 < f (u x))
    (hS : (sphere o a).Nonempty)
    {x : M} (ha' : a < dist x o) (hR' : dist x o < R) :
    sInf (u '' sphere o a) * (annulusProfile (Module.finrank ℝ E - 1) p K R (dist x o) /
      annulusProfile (Module.finrank ℝ E - 1) p K R a) ≤ u x := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsLocallyFiniteMeasure (dV I M) := volume_locallyFinite (bundleMetric I M)
  have : (dV I M).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (bundleMetric I M)
  have hR := ha.trans haR
  let m := Module.finrank ℝ E - 1
  let V := annulusProfile m p K R
  have hVa : 0 < V a := annulus_profile_pos m p hk ha haR
  have hVx : 0 < V (dist x o) := annulus_profile_pos m p hk (ha.trans ha') hR'
  have hxu := hpos x (mem_closedBall.mpr hR'.le)
  have huc := hu.continuousOn.mono hsub
  have hsa : sphere o a ⊆ closedBall o R :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall haR.le)
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere o a).exists_isMinOn hS (huc.mono hsa)
  have hleast : IsLeast (u '' sphere o a) (u z) := by
    refine ⟨mem_image_of_mem u hz,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmin hy
  rw [hleast.csInf_eq]
  by_contra! hfail
  have hlt : u x / V (dist x o) < u z / V a := by
    rw [div_lt_div_iff₀ hVx hVa]
    change u x < u z * (V (dist x o) / V a) at hfail
    rw [← mul_div_assoc] at hfail
    exact (lt_div_iff₀ hVa).mp hfail
  obtain ⟨δ,hδ,hb⟩ := exists_between hlt
  have hδ' := (div_pos hxu hVx).trans hδ
  have hb' (y : M) (hy : y ∈ sphere o a) : δ * V a < u y :=
    ((lt_div_iff₀ hVa).mp hb).trans_le (hmin hy)
  let U := ball o R \ closedBall o a
  let w := fun y => max (δ * V (dist y o) - u y) 0
  let G : M → ℝ := U.indicator (fun y =>
    let v := annulusSpeed m p K (dist y o);
    -(2*w y*v^(p-1)*(δ*v - ‖mgradient I u y‖)))
  obtain ⟨hi,hj,hh⟩ := annulus_excess_estimate (ν := dV I M) o
    (volume_absolutelyContinuous (bundleMetric I M)) ha haR hp hk hδ'.le hΩ hsub hu hw
      hb' (fun _ hy => hpos _ (sphere_subset_closedBall hy))
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
  have hx : x ∈ U := ⟨mem_ball.mpr hR', fun hx => ha'.not_ge (mem_closedBall.mp hx)⟩
  have hwc : ContinuousOn w U := by
    have hV : ContinuousOn (fun y => V (dist y o)) U :=
      (annulus_profile_continuous m p hk ha haR).comp
        (LipschitzWith.dist_left o).continuous.continuousOn
        (fun _ hy => ⟨(lt_of_not_ge (mt mem_closedBall.mpr hy.2)).le, (mem_ball.mp hy.1).le⟩)
    exact ((continuousOn_const.mul hV).sub
      (huc.mono (fun _ hy => ball_subset_closedBall hy.1))).sup continuousOn_const
  have hwpos : 0 < w x := lt_max_of_lt_left (sub_pos.mpr ((div_lt_iff₀ hVx).mp hδ))
  have hpos' : 0 < ∫ y in U, f (u y) * w y ^ 2 ∂dV I M := by
    have hn' : 0 ≤ᵐ[(dV I M).restrict U] (fun y => f (u y) * w y ^ 2) := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      exact mul_nonneg (hf _ hy.1).le (sq_nonneg _)
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn' hi).mpr
    apply (dV I M).measure_pos_of_mem_nhds (x := x)
    filter_upwards [(hwc.continuousAt (hU.mem_nhds hx)).eventually_ne hwpos.ne',
      hU.mem_nhds hx] with y hy hy'
    exact ⟨mul_ne_zero (hf _ hy'.1).ne' (pow_ne_zero _ hy),hy'⟩
  apply (hpos'.trans_le hh).not_ge
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg hδ'.le _))
  change 0 ≤ ∫ y in ball o R, G y ∂dV I M
  let g := bundleMetric I M
  have hg : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g :=
    bundleMetric_isMetricNorm
  have hi' : IntegrableOn G (ball o R) (dV I M) := hj
  refine le_of_le_of_eq ?_ (ball_integral_polar g hg o hR hi').symm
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
  obtain ⟨hs,hD,hm,_⟩ := polar_ratio_on g hg o θ.1 hθ (by omega) hk hRic
  obtain ⟨hγ,hv,hd,heq'⟩ := normalExp_ray g hg o θ.1 hθ
  exact annulus_ray_comparison hp hk ha haR hs hD hm hγ hv hd
    (fun t ht => heq' t ht.1) hΩ hsub hu ((continuousOn_norm_mgradient hΩ hu).mono hsub)
    (fun y hy => (hb' y hy).le)

end PLaplace.VolumeTransfer
end
