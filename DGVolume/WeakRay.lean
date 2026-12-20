module

public import PLaplaceApplications
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

@[expose] public section

/-!
# Weak comparison on one minimizing ray

The admissible radii can be any initial segment of the positive ray. The
density divided by the model density is extended by its pole limit and by
zero beyond the last admissible radius. The second mean value theorem for
integrals then gives the correct sign, even at a jump at the cut time.
-/

noncomputable section
namespace PLaplace.WeakRay
open Set Filter Topology MeasureTheory Existence
open scoped Interval

variable {m : ℕ} {K R p c : ℝ} {D h ρ φ ψ : ℝ → ℝ} {s : Set ℝ}

/-- For the positive radii before the cut, membership is inherited by
every smaller positive radius. No regularity of a cut-time function is used. -/
def Initial (s : Set ℝ) : Prop :=
  ∀ y ∈ s, ∀ x : ℝ, 0 < x → x ≤ y → x ∈ s

theorem initial_Ioo (b : ℝ) : Initial (Ioo 0 b) :=
  fun _ hy _ hx hxy => ⟨hx,hxy.trans_lt hy.2⟩

theorem initial_Ioc (b : ℝ) : Initial (Ioc 0 b) :=
  fun _ hy _ hx hxy => ⟨hx,hxy.trans hy.2⟩

open Classical in
def cutRatio (s : Set ℝ) (c : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then c else s.indicator ρ t

theorem cutRatio_antitone (hs : Initial s) (hc : 0 ≤ c)
    (hρ : ∀ t ∈ s, 0 ≤ ρ t) (hm : AntitoneOn ρ s)
    (hlim : Tendsto ρ (𝓝[>] 0) (𝓝 c)) :
    (∀ t, 0 ≤ cutRatio s c ρ t) ∧ AntitoneOn (cutRatio s c ρ) (Ici 0) := by
  have hn (t : ℝ) : 0 ≤ cutRatio s c ρ t := by
    by_cases ht : t = 0
    · simpa only [cutRatio,ite_eq_left ht] using hc
    rw [cutRatio,ite_eq_right ht]
    by_cases h : t ∈ s
    · rw [indicator_of_mem h]
      exact hρ t h
    rw [indicator_of_notMem h]
  refine ⟨hn,?_⟩
  intro x hx y hy hxy
  rcases (show 0 ≤ y from hy).eq_or_lt with he | hp
  · have h : x = y := le_antisymm hxy (he ▸ (show 0 ≤ x from hx))
    rw [h]
  rw [cutRatio,ite_eq_right hp.ne']
  by_cases hys : y ∈ s
  · rw [indicator_of_mem hys]
    rcases (show 0 ≤ x from hx).eq_or_lt with h | hx'
    · subst x
      rw [cutRatio,ite_eq_left rfl]
      apply ge_of_tendsto hlim
      filter_upwards [Ioo_mem_nhdsGT hp] with t ht
      exact hm (hs y hys t ht.1 ht.2.le) hys ht.2.le
    have hxs := hs y hys x hx' hxy
    rw [cutRatio,ite_eq_right hx'.ne',indicator_of_mem hxs]
    exact hm hxs hys hxy
  rw [indicator_of_notMem hys]
  exact hn x

/-- The weighted integral of the derivative of a nonnegative primitive
vanishing at the pole is nonnegative. The weight can have jumps. -/
theorem weighted_derivative_nonneg {F G : ℝ → ℝ} (hR : 0 ≤ R)
    (hm : AntitoneOn ρ (Icc 0 R)) (hn : 0 ≤ ρ R)
    (hc : ContinuousOn F (Icc 0 R)) (h0 : F 0 = 0)
    (hF : ∀ t ∈ Icc 0 R, 0 ≤ F t) (hd : ∀ t ∈ Ioo 0 R, HasDerivAt F (G t) t)
    (hi : IntervalIntegrable G volume 0 R) :
    IntervalIntegrable (fun t => ρ t * G t) volume 0 R ∧
      0 ≤ ∫ t in (0:ℝ)..R, ρ t * G t := by
  have hρ : IntervalIntegrable ρ volume 0 R := by
    apply AntitoneOn.intervalIntegrable
    rwa [uIcc_of_le hR]
  constructor
  · apply intervalIntegrable_iff.mpr
    apply hi.def'.bdd_mul hρ.def'.aestronglyMeasurable (c := ρ 0)
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le hR] at ht
    obtain ⟨h₁,h₂⟩ := hm.mapsTo_Icc (Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs,abs_of_nonneg (hn.trans h₁)]
    exact h₂
  obtain ⟨ξ,hξ,heq⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hR hn hm hi
  have hs : Icc 0 ξ ⊆ Icc (0 : ℝ) R := Icc_subset_Icc_right hξ.2
  have hi' : IntervalIntegrable G volume 0 ξ := by
    apply hi.mono_set
    rwa [uIcc_of_le hξ.1,uIcc_of_le hR]
  have he : (∫ t in (0:ℝ)..ξ, G t) = F ξ - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.1 (hc.mono hs)
      (fun t ht => hd t ⟨ht.1,ht.2.trans_le hξ.2⟩) hi'
  rw [heq,he,h0,sub_zero]
  exact mul_nonneg (hn.trans (hm (left_mem_Icc.mpr hR) (right_mem_Icc.mpr hR) hR))
    (hF ξ hξ)

/-- Weighted primitive and outward flux of the model barrier. -/
def primitive (m : ℕ) (K : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, weight K x ^ m * h x

def flux (m : ℕ) (K : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  primitive m K h t / weight K t ^ m

def barrier (m : ℕ) (p K : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, speed m p (weight K) h x

theorem primitive_spec (m : ℕ) (hk : 0 ≤ K) (hR : 0 < R)
    (hh : ContinuousOn h (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ h t) :
    ContinuousOn (primitive m K h) (Icc 0 R) ∧ primitive m K h 0 = 0 ∧
    (∀ t ∈ Icc 0 R, 0 ≤ primitive m K h t) ∧
    ∀ t ∈ Ioo 0 R, HasDerivAt (primitive m K h) (weight K t ^ m * h t) t := by
  have hc := (((weight_cont K).pow m).continuousOn.mul hh)
  have hi : IntervalIntegrable (fun x => weight K x ^ m * h x) volume 0 R :=
    (show ContinuousOn (fun x => weight K x ^ m * h x) (uIcc 0 R) from by rwa [uIcc_of_le hR.le]).intervalIntegrable
  refine ⟨?_,by simp [primitive],?_,?_⟩
  · have hp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rwa [uIcc_of_le hR.le] at hp
  · intro t ht
    apply intervalIntegral.integral_nonneg ht.1
    intro x hx
    have hw : 0 ≤ weight K x := by
      simpa only [weight_zero] using (weight_strictMono K hk).monotone hx.1
    exact mul_nonneg (pow_nonneg hw _) (hn x ⟨hx.1,hx.2.trans ht.2⟩)
  intro t ht
  have hsub : uIcc 0 t ⊆ Icc (0:ℝ) R := by
    rw [uIcc_of_le ht.1.le]
    exact Icc_subset_Icc_right ht.2.le
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht)
    (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))

/-- The weak radial divergence inequality in Lemma 2.6. The derivative of
the test may be signed. Its value at the cut time need not vanish. -/
theorem weak_ray (hk : 0 ≤ K) (hR : 0 < R) (hs : Initial s) (hc : 0 ≤ c)
    (hD : ∀ t ∈ s, 0 ≤ D t)
    (hm : AntitoneOn (fun t => D t / weight K t ^ m) s)
    (hlim : Tendsto (fun t => D t / weight K t ^ m) (𝓝[>] 0) (𝓝 c))
    (hh : ContinuousOn h (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ h t)
    (hφ : ContinuousOn φ (Icc 0 R)) (hφn : ∀ t ∈ Icc 0 R, 0 ≤ φ t)
    (hd : ∀ t ∈ Ioo 0 R, HasDerivAt φ (ψ t) t)
    (hi : IntervalIntegrable ψ volume 0 R) :
    let F (t : ℝ) := D t * (h t * φ t + flux m K h t * ψ t)
    IntervalIntegrable (s.indicator F) volume 0 R ∧
      0 ≤ ∫ t in (0:ℝ)..R, s.indicator F t := by
  let A := primitive m K h
  let G (t : ℝ) := weight K t ^ m * h t * φ t + A t * ψ t
  let ρ (t : ℝ) := D t / weight K t ^ m
  obtain ⟨hAc,hA0,hAn,hAd⟩ := primitive_spec m hk hR hh hn
  have hr (t : ℝ) (ht : t ∈ s ∩ Ioi 0) : 0 ≤ ρ t :=
    div_nonneg (hD t ht.1) (pow_pos (weight_pos K hk t ht.2) m).le
  have hs' : Initial (s ∩ Ioi 0) := fun y hy x hx he => ⟨hs y hy.1 x hx he,hx⟩
  obtain ⟨hw,hwm⟩ := cutRatio_antitone hs' hc hr (hm.mono inter_subset_left) hlim
  have hGc := ((((weight_cont K).pow m).continuousOn.mul hh).mul hφ)
  have hGi : IntervalIntegrable G volume 0 R := by
    have hGci : IntervalIntegrable (fun t => weight K t ^ m * h t * φ t) volume 0 R :=
      (show ContinuousOn (fun t => weight K t ^ m * h t * φ t) (uIcc 0 R) from by rwa [uIcc_of_le hR.le]).intervalIntegrable
    exact hGci.add (hi.continuousOn_mul (by rw [uIcc_of_le hR.le]; exact hAc))
  have hdG (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt (fun x => A x * φ x) (G t) t :=
    (hAd t ht).fun_mul (hd t ht)
  obtain ⟨hi',he⟩ := weighted_derivative_nonneg hR.le (hwm.mono Icc_subset_Ici_self) (hw R)
    (hAc.mul hφ) (by rw [Pi.mul_apply,hA0,zero_mul]) (fun t ht => mul_nonneg (hAn t ht) (hφn t ht))
    hdG hGi
  let F (t : ℝ) := D t * (h t * φ t + flux m K h t * ψ t)
  have heq : EqOn (fun t => cutRatio (s ∩ Ioi 0) c ρ t * G t)
      (s.indicator F) (uIoo 0 R) := by
    rw [uIoo_of_lt hR]
    intro t ht
    dsimp only
    rw [cutRatio,ite_eq_right ht.1.ne']
    by_cases hts : t ∈ s
    · rw [indicator_of_mem (show t ∈ s ∩ Ioi 0 from ⟨hts,ht.1⟩),indicator_of_mem hts]
      have hw' := pow_pos (weight_pos K hk t ht.1) m
      unfold ρ G A F flux
      field_simp
    rw [indicator_of_notMem (show t ∉ s ∩ Ioi 0 from fun h => hts h.1),
      indicator_of_notMem hts,zero_mul]
  exact ⟨hi'.congr_uIoo heq,he.trans_eq (intervalIntegral.integral_congr_uIoo heq)⟩

/-- The apparent quotient at zero is continuous. In particular its
linear bound and the rate of the model derivative hold at the pole. -/
theorem flux_bounds (m : ℕ) (hk : 0 ≤ K) (hR : 0 < R)
    (hh : ContinuousOn h (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ h t) :
    ∃ B ≥ 0, ∀ t ∈ Icc 0 R, flux m K h t ∈ Icc 0 (t * B) := by
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR.le) hh
  let g (t : ℝ) := h (min (max t 0) R)
  have hmem (t : ℝ) : min (max t 0) R ∈ Icc (0:ℝ) R :=
    ⟨le_min (le_max_right _ _) hR.le,min_le_right _ _⟩
  have hgc : Continuous g :=
    hh.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      (fun t => hmem t)
  have hgb (t : ℝ) (_ : 0 ≤ t) : g t ∈ Icc 0 (h a) := ⟨hn _ (hmem t),hmax (hmem t)⟩
  refine ⟨h a,hn a ha,?_⟩
  intro t ht
  have hb := flux_quotient_bounds (m := m) (weight_cont K).continuousOn
    (weight_pos K hk) (weight_mono K hk) hgc.continuousOn hgb t ht.1
  have he : primitive m K h t = ∫ x in (0:ℝ)..t, weight K x ^ m * g x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro x hx
    simp only [g,max_eq_left hx.1,min_eq_left (hx.2.trans ht.2)]
  rw [flux,he]
  exact hb

theorem flux_continuous (m : ℕ) (hk : 0 ≤ K) (hR : 0 < R)
    (hh : ContinuousOn h (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ h t) :
    ContinuousOn (flux m K h) (Icc 0 R) := by
  obtain ⟨B,_,hb⟩ := flux_bounds m hk hR hh hn
  have ha := (primitive_spec m hk hR hh hn).1
  intro t ht
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    have hlim : Tendsto (fun x : ℝ => x * B) (𝓝[Icc 0 R] 0) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ => x * B) := continuous_id.mul continuous_const
      simpa only [zero_mul] using
        (hcont.continuousWithinAt (x := (0:ℝ)) (s := Icc 0 R)).tendsto
    unfold ContinuousWithinAt
    rw [show flux m K h 0 = 0 by simp [flux,primitive] ]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hb x hx).1
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hb x hx).2
  exact (ha t ht).div ((weight_cont K).continuousWithinAt.pow m)
    (pow_pos (weight_pos K hk t hp) m).ne'

theorem barrier_spec (m : ℕ) (hp : 1 < p) (hk : 0 ≤ K) (hR : 0 < R)
    (hh : ContinuousOn h (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ h t) :
    ContinuousOn (speed m p (weight K) h) (Icc 0 R) ∧
    speed m p (weight K) h 0 = 0 ∧
    (∀ t ∈ Icc 0 R, 0 ≤ speed m p (weight K) h t ∧
      speed m p (weight K) h t ^ (p - 1) = flux m K h t) ∧
    ContinuousOn (barrier m p K h) (Icc 0 R) ∧ barrier m p K h 0 = 0 ∧
    (∀ t ∈ Icc 0 R, 0 ≤ barrier m p K h t) ∧
    ∀ t ∈ Ioo 0 R, HasDerivAt (barrier m p K h) (speed m p (weight K) h t) t := by
  have hp' := sub_pos.mpr hp
  have hc : ContinuousOn (speed m p (weight K) h) (Icc 0 R) :=
    (flux_continuous m hk hR hh hn).rpow_const (fun _ _ => Or.inr (inv_pos.mpr hp').le)
  obtain ⟨_,_,hb⟩ := flux_bounds m hk hR hh hn
  have hs (t : ℝ) (ht : t ∈ Icc 0 R) : 0 ≤ speed m p (weight K) h t :=
    Real.rpow_nonneg (hb t ht).1 _
  refine ⟨hc,?_,fun t ht => ⟨hs t ht,Real.rpow_inv_rpow (hb t ht).1 hp'.ne'⟩,?_⟩
  · simp [speed,Real.zero_rpow (inv_pos.mpr hp').ne']
  have e : primitive 0 K (speed m p (weight K) h) = barrier m p K h := by
    funext t
    simp [primitive,barrier]
  simpa only [e,pow_zero,one_mul] using primitive_spec 0 hk hR hc hs

/-- Identity with the double integral, with its flat choice of weight at K = 0. -/
theorem barrier_eq_double_integral (m : ℕ) (p K : ℝ) (h : ℝ → ℝ) (R : ℝ) :
    barrier m p K h R =
      ∫ t in (0:ℝ)..R, (∫ x in (0:ℝ)..t,
        (weight K x / weight K t) ^ m * h x) ^ (1 / (p - 1)) := by
  apply intervalIntegral.integral_congr
  intro t _
  unfold speed
  rw [one_div,← intervalIntegral.integral_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [div_pow,div_mul_eq_mul_div]

theorem barrier_eq_ballIntegral (m : ℕ) (p : ℝ) (hk : 0 < K) (h : ℝ → ℝ) (R : ℝ) :
    barrier m p K h R = Segment.ballIntegral m p K h R := by
  rw [barrier_eq_double_integral,weight_hyperbolic hk]
  rfl

/-- Any continuous scalar factor remains integrable after the polar
density is cut off, even when the admissible set excludes its endpoint. -/
theorem cut_integrable (hk : 0 ≤ K) (hR : 0 < R) (hs : Initial s) (hc : 0 ≤ c)
    (hD : ∀ t ∈ s, 0 ≤ D t)
    (hm : AntitoneOn (fun t => D t / weight K t ^ m) s)
    (hlim : Tendsto (fun t => D t / weight K t ^ m) (𝓝[>] 0) (𝓝 c))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) :
    IntervalIntegrable (s.indicator (fun t => D t * g t)) volume 0 R := by
  let r (t : ℝ) := D t / weight K t ^ m
  let w := cutRatio (s ∩ Ioi 0) c r
  have hn (t : ℝ) (ht : t ∈ s ∩ Ioi 0) : 0 ≤ r t :=
    div_nonneg (hD t ht.1) (pow_pos (weight_pos K hk t ht.2) m).le
  have hs' : Initial (s ∩ Ioi 0) := fun y hy x hx he => ⟨hs y hy.1 x hx he,hx⟩
  have hw := (cutRatio_antitone hs' hc hn (hm.mono inter_subset_left) hlim).2
  have hi : IntervalIntegrable w volume 0 R := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hR.le]
    exact hw.mono Icc_subset_Ici_self
  have hprod : ContinuousOn (fun t => weight K t ^ m * g t) (uIcc 0 R) := by
    rw [uIcc_of_le hR.le]
    exact ((weight_cont K).pow m).continuousOn.mul hg
  apply (hi.mul_continuousOn hprod).congr_uIoo
  rw [uIoo_of_lt hR]
  intro t ht
  dsimp only [w,cutRatio]
  rw [ite_eq_right ht.1.ne']
  by_cases h : t ∈ s
  · rw [indicator_of_mem (show t ∈ s ∩ Ioi 0 from ⟨h,ht.1⟩),indicator_of_mem h,
      ← mul_assoc]
    exact congrArg (fun x => x * g t) (div_mul_cancel₀ (D t)
      (pow_pos (weight_pos K hk t ht.1) m).ne')
  rw [indicator_of_notMem (show t ∉ s ∩ Ioi 0 from fun h' => h h'.1),
    indicator_of_notMem h,zero_mul]

/-- The model flux equation, including the flat model K = 0. -/
theorem flux_deriv (m : ℕ) (hk : 0 ≤ K) (hR : 0 < R)
    (hh : ContinuousOn h (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ h t)
    {t : ℝ} (ht : t ∈ Ioo 0 R) :
    HasDerivAt (flux m K h)
      (h t - m * (Flux.C K t / weight K t) * flux m K h t) t := by
  have hA := (primitive_spec m hk hR hh hn).2.2.2 t ht
  have hw := weight_pos K hk t ht.1
  have hd : HasDerivAt (fun x => weight K x ^ m)
      ((m : ℝ) * (Flux.C K t / weight K t) * weight K t ^ m) t := by
    cases m with
    | zero => simpa using hasDerivAt_const t (1 : ℝ)
    | succ n =>
      convert (Polar.model_deriv hk t).fun_pow (n+1) using 1
      rw [Nat.add_sub_cancel,pow_succ]
      field_simp
  unfold flux
  convert hA.fun_div hd (pow_pos hw m).ne' using 1
  field_simp

/-- The square of the positive part gives a continuously differentiable
test across the contact set. -/
theorem positive_square_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [max_eq_right hx.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with t ht
    simp [max_eq_right (le_of_lt ht)]
  · subst x
    rw [max_self,mul_zero]
    apply hasDerivAt_iff_tendsto_slope.mpr
    have ht : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_id.max (continuous_const (y:=(0:ℝ)))).continuousWithinAt
        (x := (0:ℝ)) (s := {(0:ℝ)}ᶜ)).tendsto
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,max_self,zero_pow (by decide : 2 ≠ 0),sub_zero,sub_zero]
    rcases le_total t 0 with h | h
    · simp [max_eq_right h]
    rw [max_eq_left h,sq,mul_div_cancel_right₀ _ (show t ≠ 0 from ht)]
  rw [max_eq_left hx.le]
  have h : HasDerivAt (fun t : ℝ => t ^ 2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht
  exact congrArg (fun a : ℝ => a^2) (max_eq_left (show 0 ≤ t from le_of_lt ht))

/-- Test by the square of the positive excess, which has zero derivative
at every contact point. Here u denotes a restriction along a ray and y its
ordinary derivative along that ray. -/
theorem weak_excess (hp : 1 < p) (hk : 0 ≤ K) (hR : 0 < R) (hs : Initial s) (hc : 0 ≤ c)
    (hD : ∀ t ∈ s, 0 ≤ D t)
    (hm : AntitoneOn (fun t => D t / weight K t ^ m) s)
    (hlim : Tendsto (fun t => D t / weight K t ^ m) (𝓝[>] 0) (𝓝 c))
    (hh : ContinuousOn h (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ h t)
    {u y : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 R)) (hy : ContinuousOn y (Icc 0 R))
    (hu' : ∀ t ∈ Ioo 0 R, HasDerivAt u (y t) t) (b δ : ℝ) :
    let w (t : ℝ) := max (b - δ * barrier m p K h t - u t) 0
    let F (t : ℝ) := D t * (h t * w t ^ 2 +
      flux m K h t * (2 * w t * (-(δ * speed m p (weight K) h t) - y t)))
    IntervalIntegrable (s.indicator F) volume 0 R ∧
      0 ≤ ∫ t in (0:ℝ)..R, s.indicator F t := by
  let w (t : ℝ) := max (b - δ * barrier m p K h t - u t) 0
  let g (t : ℝ) := 2 * w t * (-(δ * speed m p (weight K) h t) - y t)
  obtain ⟨hv,_,_,hJ,_,_,hJ'⟩ := barrier_spec m hp hk hR hh hn
  have hw : ContinuousOn w (Icc 0 R) :=
    ((continuousOn_const.sub (continuousOn_const.mul hJ)).sub hu).sup continuousOn_const
  have hg : ContinuousOn g (Icc 0 R) :=
    (continuousOn_const.mul hw).mul ((continuousOn_const.mul hv).neg.sub hy)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt (fun x => w x ^ 2) (g t) t := by
    have hi := (((hJ' t ht).const_mul δ).const_sub b).fun_sub (hu' t ht)
    exact (positive_square_deriv _).comp t hi
  exact weak_ray hk hR hs hc hD hm hlim hh hn (hw.pow 2) (fun _ _ => sq_nonneg _) hd
    ((show ContinuousOn g (uIcc 0 R) from by rwa [uIcc_of_le hR.le]).intervalIntegrable)

/-- Specialization to a minimizing interval where the radial curvature
bound, Riccati equation and first variation of the density hold. In
particular neither monotonicity of the quotient nor the weak divergence
inequality is an input. The cut time T may lie inside the ball. -/
theorem weak_ray_of_riccati {A Q : ℝ → Fin m → Fin m → ℝ} {T : ℝ}
    (hm : 0 < m) (hk : 0 ≤ K) (hR : 0 < R) (h0 : D 0 = 0)
    (hlim : Tendsto (fun t => D t / t ^ m) (𝓝[>] 0) (𝓝 1))
    (hpos : ∀ t ∈ Ioo 0 T, 0 < D t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt D (Bochner.tr (A t) * D t) t)
    (hsym : ∀ t ∈ Ioo 0 T, ∀ i j, A t i j = A t j i)
    (hA : ∀ t ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun s => A s i j)
      (-(∑ l, A t i l * A t l j) - Q t i j) t)
    (hric : ∀ t ∈ Ioo 0 T, -(m : ℝ) * K ^ 2 ≤ Bochner.tr (Q t))
    (hh : ContinuousOn h (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ h t)
    (hφ : ContinuousOn φ (Icc 0 R)) (hφn : ∀ t ∈ Icc 0 R, 0 ≤ φ t)
    (hdφ : ∀ t ∈ Ioo 0 R, HasDerivAt φ (ψ t) t)
    (hi : IntervalIntegrable ψ volume 0 R) :
    let F (t : ℝ) := D t * (h t * φ t + flux m K h t * ψ t)
    IntervalIntegrable ((Ioo 0 T).indicator F) volume 0 R ∧
      0 ≤ ∫ t in (0:ℝ)..R, (Ioo 0 T).indicator F t := by
  have hmono := (Polar.density_comparison hm hk h0 hlim hpos hd hsym hA hric).1
  have hq := Polar.quotient_limit (J := id) hk rfl (hasDerivAt_id _).hasDerivWithinAt
  have h' := hlim.mul (hq.pow m)
  rw [one_pow,mul_one] at h'
  have hlim' : Tendsto (fun t => D t / weight K t ^ m) (𝓝[>] 0) (𝓝 1) := by
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [id_eq,div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_pos ht' m).ne']
  exact weak_ray hk hR (initial_Ioo T) zero_le_one (fun t ht => (hpos t ht).le)
    hmono hlim' hh hn hφ hφn hdφ hi

end PLaplace.WeakRay
