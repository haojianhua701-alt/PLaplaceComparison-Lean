module

public import AnnulusRay
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Uniform annular comparison for p above the dimension

The Euclidean radial speed is integrable at the pole. It bounds the
denominator from above, while the outer half of the annulus gives a
lower bound for the numerator, uniform for K R ≤ 1.
-/

namespace PLaplace.VolumeTransfer
open Set MeasureTheory Existence WeakRay

private theorem model_radius_ge {K t : ℝ} (hk : 0 ≤ K) (ht : 0 ≤ t) :
    t ≤ weight K t := by
  rcases hk.eq_or_lt with h | h
  · simp [← h]
  rw [weight_hyperbolic h]
  exact Hyperbolic.area_ge h ht

/-- The fraction of the annular barrier remaining on the half ball is
bounded away from zero independently of radii and curvature parameter. -/
theorem super_annulus (m : ℕ) (p : ℝ) (hp : (m:ℝ)+1 < p) :
    ∃ θ > 0, θ ≤ 1 ∧ ∀ (K R a r : ℝ), 0 ≤ K → 0 < R → K*R ≤ 1 →
      0 < a → a < r → r ≤ R/2 →
      θ ≤ annulusProfile m p K R r / annulusProfile m p K R a := by
  let q := -(m:ℝ)/(p-1)
  have hpm : 0 < p-1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hq : -1 < q := (lt_div_iff₀ hpm).mpr (by linarith only [hp])
  have hq' : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg m)) hpm.le
  have hq1 : 0 < q+1 := by linarith only [hq]
  let c := (q+1) * Real.exp 1 ^ q / 2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min 1 c, lt_min zero_lt_one hc, min_le_left _ _, ?_⟩
  intro K R a r hk hR hKR ha har hr
  have hr0 := ha.trans har
  have hrR := hr.trans_lt (half_lt_self hR)
  have haR := har.trans hrR
  have hupper : annulusProfile m p K R a ≤ R ^ (q+1) / (q+1) := by
    have hct : ContinuousOn (fun x : ℝ => x ^ q) (Icc a R) :=
      continuousOn_id.rpow_const (fun _ hx => Or.inl (ha.trans_le hx.1).ne')
    calc
      _ ≤ ∫ x in a..R, x ^ q := by
        apply intervalIntegral.integral_mono_on haR.le
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le haR.le]
          exact annulus_speed_continuous m p hk ha R
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le haR.le]
          exact hct
        intro x hx
        have hx0 := ha.trans_le hx.1
        exact Real.rpow_le_rpow_of_nonpos hx0 (model_radius_ge hk hx0.le) hq'
      _ ≤ _ := by
        rw [integral_rpow (Or.inl hq)]
        exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg ha.le _)) hq1.le
  have hlower : R/2 * (R * Real.exp 1) ^ q ≤ annulusProfile m p K R r := by
    have hbound : weight K R ≤ R * Real.exp 1 :=
      (Spectral.weight_le_exp hk R).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKR) hR.le)
    calc
      _ ≤ (R-r) * (R * Real.exp 1) ^ q :=
        mul_le_mul_of_nonneg_right (by linarith only [hr]) (by positivity)
      _ = ∫ _x in r..R, (R * Real.exp 1) ^ q := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hrR.le intervalIntegrable_const
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hrR.le]
          exact annulus_speed_continuous m p hk hr0 R
        intro x hx
        exact Real.rpow_le_rpow_of_nonpos (weight_pos K hk _ (hr0.trans_le hx.1))
          (((weight_strictMono K hk).monotone hx.2).trans hbound) hq'
  apply (min_le_right 1 c).trans
  rw [le_div_iff₀ (annulus_profile_pos m p hk ha haR)]
  calc
    _ ≤ c * (R ^ (q+1) / (q+1)) := mul_le_mul_of_nonneg_left hupper hc.le
    _ = R/2 * (R * Real.exp 1) ^ q := by
      rw [Real.rpow_add_one hR.ne', Real.mul_rpow hR.le (Real.exp_pos 1).le]
      unfold c
      field_simp
    _ ≤ _ := hlower

end PLaplace.VolumeTransfer
