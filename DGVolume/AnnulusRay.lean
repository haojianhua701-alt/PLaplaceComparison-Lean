module

public import WeakRay
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! # Weak comparison on a minimizing ray in an annulus

The weighted radial flux is constant, and the unsigned flux equals
the inverse model density. The inner boundary must have zero excess
only on rays which are still minimizing there. There is no assumption
on the value of the test at the cut time.
-/

noncomputable section
namespace PLaplace.WeakRay
open Set Filter Topology MeasureTheory Existence Bundle Manifold Metric TauCeti.Manifold
open scoped Interval ContDiff Manifold

variable {m : ℕ} {K a R p δ : ℝ} {D φ ψ : ℝ → ℝ} {s : Set ℝ}

/-- The negative radial derivative of the annular comparison profile. -/
def annulusSpeed (m : ℕ) (p K t : ℝ) : ℝ :=
  weight K t ^ (-(m:ℝ)/(p-1))

def annulusProfile (m : ℕ) (p K R t : ℝ) : ℝ :=
  ∫ x in t..R, annulusSpeed m p K x

theorem annulus_speed_pos (m : ℕ) (p : ℝ) (hk : 0 ≤ K) (ha : 0 < a) :
    0 < annulusSpeed m p K a :=
  Real.rpow_pos_of_pos (weight_pos K hk a ha) _

theorem annulus_speed_flux (m : ℕ) (hp : 1 < p) (hk : 0 ≤ K) (ha : 0 < a) :
    annulusSpeed m p K a ^ (p-1) = 1 / weight K a ^ m := by
  have hw := weight_pos K hk a ha
  rw [annulusSpeed,← Real.rpow_mul hw.le,div_mul_cancel₀ _ (sub_pos.mpr hp).ne',
    Real.rpow_neg hw.le,Real.rpow_natCast,one_div]

theorem annulus_speed_continuous (m : ℕ) (p : ℝ) (hk : 0 ≤ K) (ha : 0 < a) (R : ℝ) :
    ContinuousOn (annulusSpeed m p K) (Icc a R) :=
  (weight_cont K).continuousOn.rpow_const fun t ht =>
    Or.inl (weight_pos K hk t (ha.trans_le ht.1)).ne'

theorem annulus_profile_pos (m : ℕ) (p : ℝ) (hk : 0 ≤ K) (ha : 0 < a) (hR : a < R) :
    0 < annulusProfile m p K R a :=
  intervalIntegral.integral_pos hR (annulus_speed_continuous m p hk ha R)
    (fun _ hx => (annulus_speed_pos m p hk (ha.trans hx.1)).le)
    ⟨a,left_mem_Icc.mpr hR.le,annulus_speed_pos m p hk ha⟩

@[simp] theorem annulus_profile_end (m : ℕ) (p K R : ℝ) :
    annulusProfile m p K R R = 0 := by simp [annulusProfile]

theorem annulus_profile_continuous (m : ℕ) (p : ℝ) (hk : 0 ≤ K) (ha : 0 < a) (hR : a < R) :
    ContinuousOn (annulusProfile m p K R) (Icc a R) := by
  rw [← uIcc_of_le hR.le]
  apply intervalIntegral.continuousOn_primitive_interval_left
  rw [uIcc_of_le hR.le]
  exact (annulus_speed_continuous m p hk ha R).integrableOn_compact isCompact_Icc

theorem annulus_profile_deriv (m : ℕ) (p : ℝ) (hk : 0 ≤ K) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) R) :
    HasDerivAt (annulusProfile m p K R) (-annulusSpeed m p K t) t := by
  have hc : ContinuousOn (annulusSpeed m p K) (Ioi 0) :=
    (weight_cont K).continuousOn.rpow_const fun x hx =>
      Or.inl (weight_pos K hk x hx).ne'
  have hi : IntervalIntegrable (annulusSpeed m p K) volume t R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.2.le]
    exact annulus_speed_continuous m p hk ht.1 R
  exact intervalIntegral.integral_hasDerivAt_left hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ ht.1)
    (hc.continuousAt (isOpen_Ioi.mem_nhds ht.1))

theorem annulus_ratio_antitone (hk : 0 ≤ K) (ha : 0 < a) (hs : Initial s)
    (hD : ∀ t ∈ s, 0 ≤ D t)
    (hm : AntitoneOn (fun t => D t / weight K t ^ m) s) (R : ℝ) :
    let ρ := s.indicator (fun t => D t / weight K t ^ m)
    (∀ t ∈ Icc a R, 0 ≤ ρ t) ∧ AntitoneOn ρ (Icc a R) := by
  let ρ := s.indicator (fun t => D t / weight K t ^ m)
  have hn (t : ℝ) (ht : t ∈ Icc a R) : ρ t ≥ 0 := by
    unfold ρ
    by_cases h : t ∈ s
    · rw [indicator_of_mem h]
      exact div_nonneg (hD t h) (pow_pos (weight_pos K hk t (ha.trans_le ht.1)) m).le
    rw [indicator_of_notMem h]
  refine ⟨hn,?_⟩
  intro x hx y _ hxy
  by_cases hy : y ∈ s
  · have hx' := hs y hy x (ha.trans_le hx.1) hxy
    rw [indicator_of_mem hy,indicator_of_mem hx']
    exact hm hx' hy hxy
  rw [indicator_of_notMem hy]
  exact hn x hx

/-- Integration by parts up to the cut. If the ray stops before the inner
sphere its density vanishes throughout the annulus. -/
theorem annulus_weak_ray (hk : 0 ≤ K) (ha : 0 < a) (hR : a < R) (hs : Initial s)
    (hD : ∀ t ∈ s, 0 ≤ D t)
    (hm : AntitoneOn (fun t => D t / weight K t ^ m) s)
    (hφ : ContinuousOn φ (Icc a R)) (hφn : ∀ t ∈ Icc a R, 0 ≤ φ t)
    (h0 : a ∈ s → φ a = 0) (hd : ∀ t ∈ Ioo a R, HasDerivAt φ (ψ t) t)
    (hψ : ContinuousOn ψ (Icc a R)) :
    let F (t : ℝ) := D t * (1 / weight K t ^ m) * ψ t
    IntervalIntegrable (s.indicator F) volume a R ∧
      0 ≤ ∫ t in a..R, s.indicator F t := by
  let ρ := s.indicator (fun t => D t / weight K t ^ m)
  have heq : s.indicator (fun t => D t * (1 / weight K t ^ m) * ψ t) =
      (fun t => ρ t * ψ t) := by
    funext t
    unfold ρ
    by_cases h : t ∈ s
    · rw [indicator_of_mem h,indicator_of_mem h,mul_one_div]
    rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  obtain ⟨hn,hρ⟩ := annulus_ratio_antitone hk ha hs hD hm R
  have hi : IntervalIntegrable ρ volume a R := by
    apply AntitoneOn.intervalIntegrable
    rwa [uIcc_of_le hR.le]
  have hc : ContinuousOn ψ (uIcc a R) := by rwa [uIcc_of_le hR.le]
  dsimp only
  rw [heq]
  refine ⟨hi.mul_continuousOn hc,?_⟩
  obtain ⟨ξ,hξ,he⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hR.le
      (hn R (right_mem_Icc.mpr hR.le)) hρ hc.intervalIntegrable
  have hsub : Icc a ξ ⊆ Icc a R := Icc_subset_Icc_right hξ.2
  have hi' : IntervalIntegrable ψ volume a ξ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hξ.1]
    exact hψ.mono hsub
  have he' := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.1
    (hφ.mono hsub) (fun _ ht => hd _ ⟨ht.1,ht.2.trans_le hξ.2⟩) hi'
  unfold ρ
  rw [he,he']
  by_cases hx : a ∈ s
  · rw [h0 hx,sub_zero]
    exact mul_nonneg (hn _ (left_mem_Icc.mpr hR.le)) (hφn _ hξ)
  rw [indicator_of_notMem hx,zero_mul]

/-- The squared positive part of the radial difference is a valid test,
even when that difference changes sign inside the annulus. We compare its
derivative against a majorant X for the solution's absolute radial slope. -/
theorem annulus_weak_excess (hp : 1 < p) (hk : 0 ≤ K) (ha : 0 < a)
    (hR : a < R) (hs : Initial s) (hD : ∀ t ∈ s, 0 ≤ D t)
    (hm : AntitoneOn (fun t => D t / weight K t ^ m) s)
    {u y X : ℝ → ℝ} (hu : ContinuousOn u (Icc a R)) (hy : ContinuousOn y (Icc a R))
    (hu' : ∀ t ∈ Ioo a R, HasDerivAt u (y t) t)
    (hX : ContinuousOn X (Icc a R)) (hb : ∀ t ∈ Icc a R, |y t| ≤ X t)
    (h0 : a ∈ s → δ * annulusProfile m p K R a ≤ u a) :
    let w (t : ℝ) := max (δ * annulusProfile m p K R t - u t) 0
    let v := annulusSpeed m p K
    let F (t : ℝ) := D t * (-(2*w t*v t^(p-1)*(δ*v t-X t)))
    0 ≤ ∫ t in a..R, s.indicator F t := by
  let w (t : ℝ) := max (δ * annulusProfile m p K R t - u t) 0
  let v := annulusSpeed m p K
  let ψ (t : ℝ) := 2*w t * (δ * (-v t) - y t)
  have hJ := annulus_profile_continuous m p hk ha hR
  have hv := annulus_speed_continuous m p hk ha R
  have hw : ContinuousOn w (Icc a R) :=
    ((continuousOn_const.mul hJ).sub hu).sup continuousOn_const
  have hψ : ContinuousOn ψ (Icc a R) :=
    (continuousOn_const.mul hw).mul ((continuousOn_const.mul hv.neg).sub hy)
  have hd (t : ℝ) (ht : t ∈ Ioo a R) :
      HasDerivAt (fun r => w r ^ 2) (ψ t) t := by
    have hJ' := annulus_profile_deriv m p hk (t := t)
      (show t ∈ Ioo (0:ℝ) R from ⟨ha.trans ht.1,ht.2⟩)
    have hi := (hJ'.const_mul δ).fun_sub (hu' t ht)
    exact (positive_square_deriv _).comp t hi
  have hz (hx : a ∈ s) : w a ^ 2 = 0 := by
    simp only [w,max_eq_right (sub_nonpos.mpr (h0 hx)),zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨h1,h2⟩ := annulus_weak_ray hk ha hR hs hD hm
    (hw.pow 2) (fun _ _ => sq_nonneg _) hz hd hψ
  let ρ := s.indicator (fun t => D t / weight K t ^ m)
  let g := fun t => -(2*w t * (δ*v t-X t))
  have hρ := (annulus_ratio_antitone hk ha hs hD hm R).2
  have hi : IntervalIntegrable ρ volume a R := by
    apply AntitoneOn.intervalIntegrable
    rwa [uIcc_of_le hR.le]
  have hg : ContinuousOn g (uIcc a R) := by
    rw [uIcc_of_le hR.le]
    exact ((continuousOn_const.mul hw).mul ((continuousOn_const.mul hv).sub hX)).neg
  have hbnd := hi.mul_continuousOn hg
  let F := fun t => D t * (-(2*w t*v t^(p-1)*(δ*v t-X t)))
  have heq : EqOn (fun t => ρ t * g t) (s.indicator F) (uIcc a R) := by
    rw [uIcc_of_le hR.le]
    intro t ht
    dsimp only [ρ,g]
    by_cases h : t ∈ s
    · rw [indicator_of_mem h,indicator_of_mem h]
      unfold F v
      rw [annulus_speed_flux m hp hk (ha.trans_le ht.1)]
      ring
    rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  have h3 := intervalIntegral.integral_congr (μ := volume) heq
  refine (h2.trans (intervalIntegral.integral_mono_on hR.le h1 hbnd ?_)).trans_eq h3
  intro t ht
  dsimp only [ρ,g]
  by_cases h : t ∈ s
  · rw [indicator_of_mem h,indicator_of_mem h,mul_one_div]
    have hn : 0 ≤ D t / weight K t ^ m :=
      div_nonneg (hD t h) (pow_pos (weight_pos K hk t (ha.trans_le ht.1)) m).le
    apply mul_le_mul_of_nonneg_left _ hn
    have h2w : 0 ≤ 2 * w t := mul_nonneg (by norm_num) (le_max_right _ _)
    have h' := mul_le_mul_of_nonneg_left (abs_le.mp (hb t ht)).1 h2w
    unfold ψ
    linarith only [h']
  rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]

section Indicator

variable {M : Type*} [MetricSpace M] {o : M} {γ : ℝ → M}

/-- Restrict the integral over a full radius interval to the geometric
annulus. This identity uses only minimizing radii, including either
convention at the last minimizing time. -/
theorem annulus_indicator_integral (ha : 0 < a) (hR : a < R)
    (he : ∀ t ∈ s, dist (γ t) o = t) (D : ℝ → ℝ) (G : M → ℝ) :
    (∫ t in (0:ℝ)..R, s.indicator (fun r => D r *
      (ball o R \ closedBall o a).indicator G (γ r)) t) =
    ∫ t in a..R, s.indicator (fun r => D r * G (γ r)) t := by
  have h' : EqOn (s.indicator (fun r => D r *
      (ball o R \ closedBall o a).indicator G (γ r)))
      ((Ioo a R).indicator (s.indicator (fun r => D r * G (γ r)))) (Ioo 0 R) := by
    intro t ht
    by_cases hx : t ∈ s
    · have hmem : γ t ∈ ball o R \ closedBall o a ↔ t ∈ Ioo a R := by
        rw [Set.mem_sdiff,mem_ball,mem_closedBall,he t hx,not_le,mem_Ioo,and_comm]
      by_cases hy : t ∈ Ioo a R
      · rw [indicator_of_mem hx,indicator_of_mem (hmem.mpr hy),
          indicator_of_mem hy,indicator_of_mem hx]
      rw [indicator_of_mem hx,indicator_of_notMem (mt hmem.mp hy),
        indicator_of_notMem hy,mul_zero]
    by_cases hy : t ∈ Ioo a R
    · rw [indicator_of_notMem hx,indicator_of_mem hy,indicator_of_notMem hx]
    rw [indicator_of_notMem hx,indicator_of_notMem hy]
  have hsub : Ioo a R ⊆ Ioo (0:ℝ) R := Ioo_subset_Ioo ha.le le_rfl
  rw [intervalIntegral.integral_of_le (ha.trans hR).le,integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h',setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr hsub,intervalIntegral.integral_of_le hR.le,integral_Ioc_eq_integral_Ioo]

end Indicator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {o : M} {γ : ℝ → M} {Ω : Set M} {u : M → ℝ}

/-- The signed annulus comparison on a unit-speed geodesic. No condition
is imposed on u at the terminal cut time. The comparison is evaluated
only where the geodesic realizes distance from the center. -/
theorem annulus_ray_comparison
    (hp : 1 < p) (hk : 0 ≤ K) (ha : 0 < a) (hR : a < R)
    (hs : Initial s) (hD : ∀ t ∈ s, 0 ≤ D t)
    (hm : AntitoneOn (fun t => D t / weight K t ^ m) s)
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hv : ∀ t, ‖mfderiv 𝓘(ℝ) I γ t (1:ℝ)‖ = 1)
    (hl : ∀ t, 0 ≤ t → dist (γ t) o ≤ t) (he : ∀ t ∈ s, dist (γ t) o = t)
    (hΩ : IsOpen Ω) (hsub : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hX : ContinuousOn (fun x => ‖mgradient I u x‖) (closedBall o R))
    (hb : ∀ x ∈ sphere o a, δ * annulusProfile m p K R a ≤ u x) :
    let G := (ball o R \ closedBall o a).indicator (fun x =>
      let r := dist x o
      let w := max (δ * annulusProfile m p K R r - u x) 0
      let v := annulusSpeed m p K r;
      -(2*w*v^(p-1)*(δ*v - ‖mgradient I u x‖)))
    0 ≤ ∫ t in (0:ℝ)..R, s.indicator (fun r => D r * G (γ r)) t := by
  have hmem : MapsTo γ (Icc a R) (closedBall o R) :=
    fun t ht => mem_closedBall.mpr ((hl t (ha.le.trans ht.1)).trans ht.2)
  have hd (t : ℝ) (ht : t ∈ Icc a R) : ContMDiffAt I 𝓘(ℝ) 1 u (γ t) :=
    hu.contMDiffAt (hΩ.mem_nhds (hsub (hmem ht)))
  have hc (t : ℝ) (ht : t ∈ Icc a R) : ContDiffAt ℝ 1 (u ∘ γ) t :=
    contMDiffAt_iff_contDiffAt.mp ((hd t ht).comp t ((hγ.of_le (by simp : 1 ≤ ∞)) t))
  have hc' : ContinuousOn (deriv (u ∘ γ)) (Icc a R) :=
    fun t ht => ((hc t ht).derivWithin (m := 0) le_rfl).continuousAt.continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Ioo a R) :
      HasDerivAt (u ∘ γ) (deriv (u ∘ γ) t) t :=
    ((hc t (Ioo_subset_Icc_self ht)).differentiableAt (by simp)).hasDerivAt
  have hbound (t : ℝ) (ht : t ∈ Icc a R) :
      |deriv (u ∘ γ) t| ≤ ‖mgradient I u (γ t)‖ :=
    Segment.along_unit_curve (hγ.mdifferentiable (by simp) t) (by rw [curveVelocity_apply]; exact hv t)
      ((hd t ht).mdifferentiableAt (by simp))
  have h0 (hx : a ∈ s) : δ * annulusProfile m p K R a ≤ (u ∘ γ) a :=
    hb _ (mem_sphere.mpr (he a hx))
  have h := annulus_weak_excess hp hk ha hR hs hD hm
    (fun t ht => (hc t ht).continuousAt.continuousWithinAt) hc' hder
    (hX.comp hγ.continuous.continuousOn hmem) hbound h0
  dsimp only
  rw [annulus_indicator_integral ha hR he]
  apply h.trans_eq
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ s
  · rw [indicator_of_mem ht,indicator_of_mem ht]
    dsimp only [Function.comp_apply]
    rw [he t ht]
  rw [indicator_of_notMem ht,indicator_of_notMem ht]

end PLaplace.WeakRay
