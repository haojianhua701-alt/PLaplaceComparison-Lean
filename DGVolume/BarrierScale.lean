module

public import ContinuationRegular

/-! # Scaling the integral comparison in the original metric -/

@[expose] public section
noncomputable section
namespace PLaplace.Continuation
open Set Filter Topology PLaplace.Existence PLaplace.WeakRay

theorem barrier_scale (m : ℕ) {p K r μ : ℝ} {f : ℝ → ℝ}
    (hp : 1 < p) (hK : 0 ≤ K) (hr : 0 < r) (hm : 0 < μ)
    (hf : ∀ t ∈ Icc 0 r, 0 ≤ f t) :
    barrier m p (K/μ) f r =
      barrier m p K (fun t => μ^p * f (μ*t)) (r/μ) := by
  rw [barrier_eq_double_integral,barrier_eq_double_integral]
  let F := fun t => (∫ x in (0:ℝ)..t,
      (weight (K/μ) x / weight (K/μ) t)^m * f x) ^ (1 / (p-1))
  have hc := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := r/μ) F μ
  rw [mul_zero,mul_div_cancel₀ _ hm.ne',smul_eq_mul,← intervalIntegral.integral_const_mul] at hc
  rw [← hc]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (div_pos hr hm).le] at ht
  let G := fun x => (weight (K/μ) x / weight (K/μ) (μ*t))^m * f x
  let b := ∫ x in (0:ℝ)..μ*t, G x
  have hw (x : ℝ) (hx : 0 ≤ x) : 0 ≤ weight (K/μ) x := by
    simpa only [weight_zero] using (weight_strictMono (K/μ) (div_nonneg hK hm.le)).monotone hx
  have hb : 0 ≤ b := by
    apply intervalIntegral.integral_nonneg (mul_nonneg hm.le ht.1)
    intro x hx
    exact mul_nonneg (pow_nonneg (div_nonneg (hw x hx.1) (hw _ (mul_nonneg hm.le ht.1))) _)
      (hf x ⟨hx.1,hx.2.trans ((le_div_iff₀' hm).mp ht.2)⟩)
  have he : (∫ x in (0:ℝ)..t,
      (weight K x / weight K t)^m * (μ^p * f (μ*x))) = μ^(p-1) * b := by
    have he' := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := t) G μ
    rw [mul_zero,smul_eq_mul] at he'
    unfold b
    rw [← he',← mul_assoc,Real.rpow_sub_one hm.ne',div_mul_cancel₀ _ hm.ne',
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [G]
    rw [weight_rescale K _ hm,weight_rescale K _ hm,mul_div_cancel_left₀ _ hm.ne',
      mul_div_cancel_left₀ _ hm.ne',mul_div_mul_left _ _ hm.ne']
    ring
  dsimp only
  rw [he,Real.mul_rpow (Real.rpow_nonneg hm.le _) hb,one_div,
    Real.rpow_rpow_inv hm.le (sub_pos.mpr hp).ne']
  simp only [F,one_div,b,G]

end PLaplace.Continuation
end
