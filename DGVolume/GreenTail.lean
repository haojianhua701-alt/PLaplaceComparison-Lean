module

public import PLaplaceApplications
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The hyperbolic Green coordinate

The normalization is fixed by the integral to infinity. We bound the
integrand by a positive derivative to obtain integrability. At the pole
the product of the tail and the reciprocal integrand tends to zero
whether or not the tail itself has a finite limit.
-/

noncomputable section
namespace PLaplace.Green
open Set Filter Topology MeasureTheory Flux

variable {K β r : ℝ}

def tail (K β r : ℝ) : ℝ := ∫ t in Ioi r, S K t ^ (-β)

theorem tail_weight_decay (hK : 0 < K) (hβ : 0 < β) :
    Tendsto (fun t => S K t ^ (-β)) atTop (𝓝 0) := by
  have hs : Tendsto (S K) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact Hyperbolic.area_ge hK ht
  exact (tendsto_rpow_neg_atTop hβ).comp hs

private theorem tail_weight_cont (β : ℝ) (hK : 0 < K) :
    ContinuousOn (fun t => S K t ^ (-β)) (Ioi 0) := by
  have hc : ContinuousOn (S K) (Ioi 0) :=
    fun t _ => (s_deriv hK t).continuousAt.continuousWithinAt
  exact hc.rpow_const (fun _ ht => Or.inl (s_pos hK ht).ne')

theorem tail_integrable (hK : 0 < K) (hβ : 0 < β) (hr : 0 < r) :
    IntegrableOn (fun t => S K t ^ (-β)) (Ioi r) := by
  let F := fun t => -(S K t ^ (-β)) / (β*K)
  let D := fun t => C K t / (K*S K t) * S K t ^ (-β)
  have hd (t : ℝ) (ht : t ∈ Ici r) : HasDerivAt F (D t) t := by
    have hs := s_pos hK (hr.trans_le ht)
    have h := ((s_deriv hK t).rpow_const (p := -β) (Or.inl hs.ne')).neg.div_const (β*K)
    refine h.congr_deriv ?_
    rw [Real.rpow_sub_one hs.ne' (-β)]
    unfold D
    field_simp
  have hcmp (t : ℝ) (ht : t ∈ Ioi r) : S K t ^ (-β) ≤ D t := by
    have hs := s_pos hK (hr.trans ht)
    apply le_mul_of_one_le_left (Real.rpow_pos_of_pos hs _).le
    rw [one_le_div (mul_pos hK hs), S, mul_div_cancel₀ _ hK.ne']
    exact (Real.sinh_lt_cosh _).le
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa only [neg_zero, zero_div] using (tail_weight_decay hK hβ).neg.div_const (β*K)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun t ht =>
    (Real.rpow_pos_of_pos (s_pos hK (hr.trans ht)) _).le.trans (hcmp t ht)) hlim
  have hc := (tail_weight_cont β hK).mono (Ioi_subset_Ioi hr.le)
  apply Integrable.mono' hi (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (s_pos hK (hr.trans ht)) _).le]
  exact hcmp t ht

theorem tail_deriv (hK : 0 < K) (hβ : 0 < β) (hr : 0 < r) :
    HasDerivAt (tail K β) (-(S K r ^ (-β))) r := by
  have hc := tail_weight_cont β hK
  have hi : IntervalIntegrable (fun t => S K t ^ (-β)) volume r r := by simp
  have hd := (intervalIntegral.integral_hasDerivAt_left hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hr)
    (hc.continuousAt (Ioi_mem_nhds hr))).add_const (tail K β r)
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht
  exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Ioi_sub_Ioi'
    (tail_integrable hK hβ ht) (tail_integrable hK hβ hr))

theorem tail_zero (K β : ℝ) : Tendsto (tail K β) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero (f := fun t => S K t ^ (-β)) tendsto_id

theorem positive_of_decay {F D : ℝ → ℝ} (hd : ∀ t ≥ r, HasDerivAt F (D t) t)
    (hneg : ∀ t > r, D t < 0) (hl : Tendsto F atTop (𝓝 0)) : 0 < F r := by
  have hm : StrictAntiOn F (Ici r) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro t ht
    rw [(hd t (le_of_lt ht)).deriv]
    exact hneg _ ht
  have hrt := lt_add_one r
  refine lt_of_le_of_lt ?_ (hm le_rfl hrt.le hrt)
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop (r+1)] with t ht
  exact hm.antitoneOn hrt.le (hrt.le.trans ht) ht

theorem tail_pos (hK : 0 < K) (hβ : 0 < β) (hr : 0 < r) : 0 < tail K β r :=
  positive_of_decay (fun _ ht => tail_deriv hK hβ (hr.trans_le ht))
    (fun _ ht => neg_neg_of_pos (Real.rpow_pos_of_pos (s_pos hK (hr.trans ht)) _))
    (tail_zero K β)

theorem tail_mul_zero (hK : 0 < K) (hβ : 0 < β) :
    Tendsto (fun r => tail K β r * S K r ^ β) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hb.trans (mul_pos (tail_pos hK hβ hr) (Real.rpow_pos_of_pos (s_pos hK hr) _))
  intro b hb
  let a := b/2
  have ha : 0 < a := half_pos hb
  have hc : ContinuousAt (fun r => tail K β a * S K r ^ β) 0 :=
    continuousAt_const.mul ((s_deriv hK 0).continuousAt.rpow_const (Or.inr hβ.le))
  have hsmall : tail K β a * S K 0 ^ β < a := by simpa [S, Real.zero_rpow hβ.ne']
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha),
    mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds hsmall))] with r hr hra hs
  have hr' : 0 < r := hr
  have hra' : r ≤ a := le_of_lt hra
  have hsr := s_pos hK hr'
  have hi : tail K β r - tail K β a ≤ a * S K r ^ (-β) := by
    rw [tail, tail, intervalIntegral.integral_Ioi_sub_Ioi (tail_integrable hK hβ hr') hra']
    calc
      _ ≤ ∫ _x in r..a, S K r ^ (-β) := by
        refine intervalIntegral.integral_mono_on hra' ?_ intervalIntegrable_const ?_
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hra']
          exact (tail_weight_cont β hK).mono (fun _ ht => hr'.trans_le ht.1)
        intro t ht
        exact Real.rpow_le_rpow_of_nonpos hsr (div_le_div_of_nonneg_right
          (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left ht.1 hK.le)) hK.le) (neg_nonpos.mpr hβ.le)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (sub_le_self a hr'.le) (Real.rpow_pos_of_pos hsr _).le
  have h := mul_le_mul_of_nonneg_right hi (Real.rpow_pos_of_pos hsr β).le
  rw [sub_mul, Real.rpow_neg hsr.le, mul_assoc a,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hsr β).ne', mul_one] at h
  change tail K β a * S K r ^ β < a at hs
  change tail K β r * S K r ^ β < b
  linarith only [h, hs, show a = b/2 from rfl]

end PLaplace.Green
