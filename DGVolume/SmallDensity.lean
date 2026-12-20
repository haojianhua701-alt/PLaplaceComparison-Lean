module

public import Selection
public import MetricVolume
public import ModelTransfer
public import VolumeAbsolute
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow

/-! # Small density excludes a large interior scale (Proposition 2.7) -/

@[expose] public section
noncomputable section
namespace PLaplace.SmallDensity
open Set Metric MeasureTheory Filter Topology PLaplace.Selection

variable {X : Type*} [MetricSpace X] {o x : X} {R L D : ℝ} {n : ℕ} {w : X → ℝ}

/-- A point selected from the density itself satisfies the required
doubling condition as soon as its weighted height exceeds four. -/
theorem select [ProperSpace X] (hr : 0 < R)
    (hp : ∀ z ∈ ball o (2*R), 0 < w z) (hc : ContinuousOn w (ball o (2*R))) :
    (∀ y ∈ ball o (3*R/2), w y ≤ 16/R) ∨
    ∃ x ∈ ball o (7*R/4), 0 < w x ∧ 1/w x < 4*R ∧
      ball x (2/w x) ⊆ ball o (2*R) ∧ ∀ y ∈ ball x (2/w x), w y ≤ 2*w x := by
  have hi : closedBall o (7*R/4) ⊆ ball o (2*R) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨x,l,h⟩ := exists_pick (γ := 1/2) (by norm_num)
    (show 0 < 7*R/4 by positivity) (hp o (mem_ball_self (by positivity))) (hc.mono hi)
  have hg : (2:ℝ)*(1/2) = 1 := by norm_num
  by_cases hbig : 4 < l*w x
  · right
    have hv := h.val
    have hr' : 2/w x < l/2 := (div_lt_iff₀ hv).mpr (by linarith only [hbig])
    have ht : 1/w x < 4*R := by
      have hlt := div_lt_div_of_pos_right (show (1:ℝ)<2 by norm_num) hv
      linarith only [hlt,hr',h.le_radius,hr]
    have hloc (y : X) (hy : y ∈ ball x (2/w x)) :
        y ∈ ball o (2*R) ∧ w y ≤ 2*w x := by
      obtain ⟨h1,h2⟩ := h.doubling (by norm_num) y
        (mem_closedBall.mpr ((mem_ball.mp hy).trans hr').le)
      rw [hg,Real.rpow_one] at h2
      exact ⟨hi (ball_subset_closedBall h1),h2⟩
    exact ⟨x,h.interior,hv,ht,fun y hy => (hloc y hy).1,fun y hy => (hloc y hy).2⟩
  left
  intro y hy
  have hdist := mem_ball.mp hy
  have hy' : y ∈ closedBall o (7*R/4) := mem_closedBall.mpr (by linarith)
  have hm := h.maximal y hy'
  rw [hg,Real.rpow_one,Real.rpow_one] at hm
  have hl := mul_le_mul_of_nonneg_right
    (show R/4 ≤ 7*R/4-dist y o by linarith) (hp _ (hi hy')).le
  rw [le_div_iff₀ hr]
  linarith only [hl,hm,le_of_not_gt hbig]

/-- A logarithmic oscillation bound on the doubled ball yields a
quantitative lower bound on the concentric half ball. -/
theorem log_lower {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h : Real.log b - Real.log c ≤ L) : Real.exp (-L) * b ≤ c := by
  rw [← Real.exp_log hb,← Real.exp_add]
  exact (Real.exp_le_exp.mpr (show -L + Real.log b ≤ Real.log c by linarith)).trans_eq
    (Real.exp_log hc)

variable [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ]

theorem mass_on_ball (hc : 0 < L)
    (hw : ∀ z ∈ ball o (2*R), 0 < w z)
    (hi : IntegrableOn (fun z => w z ^ n) (ball o (2*R)) μ)
    (hsub : ball x (1/w x) ⊆ ball o (2*R)) (hx : 0 < w x)
    (hl : ∀ y ∈ ball x (1/w x), L*w x ≤ w y) :
    (L*w x)^n * μ.real (ball x (1/w x)) ≤ ∫ y in ball o (2*R), w y ^ n ∂μ := by
  have hsmall := hi.mono_set hsub
  have hcst : IntegrableOn (fun _ : X => (L*w x)^n) (ball x (1/w x)) μ :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hm := setIntegral_mono_on hcst hsmall measurableSet_ball
    (fun y hy => pow_le_pow_left₀ (mul_pos hc hx).le (hl y hy) n)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hm
  refine hm.trans (setIntegral_mono_set hi ?_ (ae_of_all _ fun _ h => hsub h))
  filter_upwards [ae_restrict_mem (show MeasurableSet (ball o (2*R)) from measurableSet_ball)] with z hz
  exact pow_nonneg (hw z hz).le _

/-- The normalized integral bounds the largest interior scale. The
comparison input is centered at any point of the smaller ball, and the
oscillation estimate is needed only where the density doubles. -/
theorem small_density (hr : 0 < R) (hD : 0 < D)
    (hw : ∀ z ∈ ball o (2*R), 0 < w z) (hc : ContinuousOn w (ball o (2*R)))
    (hi : IntegrableOn (fun z => w z ^ n) (ball o (2*R)) μ)
    (hpos : 0 < μ.real (ball o (2*R)))
    (hvol : ∀ x ∈ ball o (7*R/4), ∀ r : ℝ, 0 < r → r < 4*R →
      μ.real (ball o (2*R)) ≤ D*(R/r)^n * μ.real (ball x r))
    (hlocal : ∀ x ∈ ball o (7*R/4), ball x (2/w x) ⊆ ball o (2*R) →
      (∀ y ∈ ball x (2/w x), w y ≤ 2*w x) →
      ∀ y ∈ ball x (1/w x), Real.log (w x) - Real.log (w y) ≤ L)
    (hsmall : R^n / μ.real (ball o (2*R)) * (∫ y in ball o (2*R), w y ^ n ∂μ) ≤
      Real.exp (-L)^n / (2*D)) :
    ∀ y ∈ ball o (3*R/2), w y ≤ 16/R := by
  rcases select hr hw hc with h|⟨x,hx,hp,ht,hsub,hbound⟩
  · exact h
  have hsize : ball x (1/w x) ⊆ ball o (2*R) :=
    (ball_subset_ball (div_le_div_of_nonneg_right (by norm_num) hp.le)).trans hsub
  have hm := mass_on_ball (Real.exp_pos (-L)) hw hi hsize hp
    (fun y hy => log_lower hp (hw y (hsize hy)) (hlocal x hx hsub hbound y hy))
  have hb := hvol x hx (1/w x) (by positivity) ht
  rw [div_div_eq_mul_div,div_one,mul_pow] at hb
  rw [mul_pow] at hm
  have hh := mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.exp_pos (-L)).le n)
  have hq := mul_le_mul_of_nonneg_left hm (mul_pos hD (pow_pos hr n)).le
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hpos (by positivity)] at hsmall
  exfalso
  linarith only [hh,hq,hsmall,mul_pos (pow_pos (Real.exp_pos (-L)) n) hpos]

end PLaplace.SmallDensity
end

noncomputable section
namespace PLaplace.SmallDensity
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Comparison.Volume.Model
open PLaplace.VolumeTransfer
open scoped Manifold ContDiff ENNReal
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {K R : ℝ} {o : M}

local instance densityBorel : MeasurableSpace M := borel M
local instance densityIsBorel : BorelSpace M := ⟨rfl⟩

def ratio (n : ℕ) := modelVolume (-((1:ℝ)^2)) n 4 / euclideanUnitBallVolume n

theorem ratio_pos {n : ℕ} (hn : 0 < n) : 0 < ratio n :=
  div_pos ((mul_pos (euclideanUnitBallVolume_pos n) (pow_pos (by norm_num : (0:ℝ)<4) n)).trans_le
    (euclideanUnitBallVolume_mul_pow_le_modelVolume_neg_sq hn (by norm_num)))
    (euclideanUnitBallVolume_pos n)

/-- The curvature bound can be weakened to −1/R². This permits a single
dimension-dependent constant, the model volume at radius four. -/
theorem volume_ratio [SigmaCompactSpace M] (hn : 0 < Module.finrank ℝ E)
    (hR : 0 < R) (hk : 0 ≤ K) (hkr : K*R ≤ 1)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o (6*R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2)))) :
    let μ := riemannianVolumeMeasure I M (bundleMetric I M)
    ∀ x ∈ ball o (7*R/4), ∀ r : ℝ, 0 < r → r < 4*R →
      μ.real (ball o (2*R)) ≤ ratio (Module.finrank ℝ E) * (R/r)^(Module.finrank ℝ E) *
        μ.real (ball x r) := by
  let g := bundleMetric I M
  have hg := bundleMetric_isMetricNorm (I := I) (M := M)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    hg.isContinuousRiemannianBundle
  have : ProperSpace M := properSpace_of_completeSpace I
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  let n := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  have : IsLocallyFiniteMeasure μ := volume_locallyFinite g
  dsimp only
  intro x hx r hr hr'
  have h4 : 0 < 4*R := by positivity
  have hxo := mem_ball.mp hx
  have hi : ball o (2*R) ⊆ ball x (4*R) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    linarith only [hy,hxo,dist_triangle y o x,dist_comm o x,hR]
  have hRic' : BonnetMyers.ricciBoundedBelowOn g (ball x (4*R))
      (((n - 1 : ℕ) : ℝ) * (-((1/R)^2))) := by
    intro y hy v
    have hy' : y ∈ ball o (6*R) := by
      rw [mem_ball] at hy ⊢
      linarith only [hy,hxo,dist_triangle y x o,hR]
    have hk' := (le_div_iff₀ hR).mpr hkr
    apply le_trans _ (hRic y hy' v)
    apply mul_le_mul_of_nonneg_right _ (by simp only [g,bundleMetric_inner]; exact real_inner_self_nonneg)
    exact mul_le_mul_of_nonneg_left (neg_le_neg (pow_le_pow_left₀ hk hk' 2))
      (Nat.cast_nonneg _)
  have h4' := hRic'
  rw [← riemannian_ball_eq (I := I) x h4] at h4'
  have hb := localBishopGromov_cross g hg x (-((1/R)^2))
    ⟨ENNReal.ofReal (4*R),ENNReal.ofReal_pos.mpr h4⟩ h4' hr hr'.le
    (by rw [bishopGromovRadius_of_nonpos (neg_nonpos.mpr (sq_nonneg _))])
  unfold AsymptoticVolumeRatio.ballVolume at hb
  rw [riemannian_ball_eq (I := I) x h4,riemannian_ball_eq (I := I) x hr,
    mul_comm 4 R,modelVolume_neg_sq_scale 1 R 4 _ zero_le_one hR hn] at hb
  have hl := euclideanUnitBallVolume_mul_pow_le_modelVolume_neg_sq
    (q := 1/R) hn hr.le
  have hp := euclideanUnitBallVolume_pos n
  have hmod : 0 < modelVolume (-((1:ℝ)^2)) n 4 := by
    exact (mul_pos hp (pow_pos (by norm_num : (0:ℝ) < 4) n)).trans_le
      (euclideanUnitBallVolume_mul_pow_le_modelVolume_neg_sq hn (by norm_num))
  have hh := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (show μ (ball x r) ≠ ⊤ from measure_ball_lt_top.ne)) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ((mul_pos hp (pow_pos hr n)).le.trans hl),
    ENNReal.toReal_ofReal (mul_pos (pow_pos hR n) hmod).le] at hh
  have hm : μ.real (ball o (2*R)) ≤ μ.real (ball x (R*4)) :=
    measureReal_mono (by rw [mul_comm R 4]; exact hi)
  have hv := (mul_le_mul hm hl (mul_pos hp (pow_pos hr n)).le measureReal_nonneg).trans hh
  change μ.real (ball o (2*R)) ≤ ratio n * (R/r)^n * μ.real (ball x r)
  rw [ratio,div_pow]
  change μ.real (ball o (2*R)) * (euclideanUnitBallVolume n * r^n) ≤
    R^n * modelVolume (-((1:ℝ)^2)) n 4 * μ.real (ball x r) at hv
  rw [one_pow] at hv
  field_simp
  linarith only [hv]

end PLaplace.SmallDensity
end
