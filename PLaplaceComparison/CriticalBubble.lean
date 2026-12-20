module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The radial identity in Theorem 1.5

The parameter in the Aubin–Talenti profile is fixed by the source coefficient
and the maximum. We differentiate the explicit real profile, including at
the centre, and eliminate the radius to obtain the identity (criticalF).
This computation does not use a classification theorem.
-/

noncomputable section
namespace PLaplace.CriticalBubble

/-- The constant d in the critical profile, with critical exponent np/(n-p). -/
def scale (n p a c : ℝ) : ℝ :=
  (p - 1) / (n - p) * (c / n) ^ (1 / (p - 1)) *
    a ^ ((n * p / (n - p) - p) / (p - 1))

def base (n p a c r : ℝ) : ℝ := 1 + scale n p a c * r ^ (p / (p - 1))

def profile (n p a c r : ℝ) : ℝ :=
  a * base n p a c r ^ (-((n - p) / p))

variable {n p a c r : ℝ}

private theorem exponent_gt_one (hp : 1 < p) : 1 < p / (p - 1) := by
  apply (lt_div_iff₀ (sub_pos.mpr hp)).mpr
  linarith

theorem scale_pos (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c) :
    0 < scale n p a c :=
  mul_pos (mul_pos (div_pos (sub_pos.mpr hp) (sub_pos.mpr hn))
    (Real.rpow_pos_of_pos (div_pos hc ((zero_lt_one.trans hp).trans hn)) _))
    (Real.rpow_pos_of_pos ha _)

theorem base_pos (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c) (hr : 0 ≤ r) :
    0 < base n p a c r :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (scale_pos hp hn ha hc).le (Real.rpow_nonneg hr _))

theorem profile_pos (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c) (hr : 0 ≤ r) :
    0 < profile n p a c r :=
  mul_pos ha (Real.rpow_pos_of_pos (base_pos hp hn ha hc hr) _)

theorem profile_zero (n a c : ℝ) (hp : 1 < p) : profile n p a c 0 = a := by
  rw [profile, base, Real.zero_rpow (zero_lt_one.trans (exponent_gt_one hp)).ne',
    mul_zero, add_zero, Real.one_rpow, mul_one]

/-- Since p/(p-1) > 1, differentiating the real power also works at r = 0. -/
theorem profile_deriv (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c) (hr : 0 ≤ r) :
    HasDerivAt (profile n p a c)
      (-(profile n p a c r * ((n - p) / (p - 1) * scale n p a c) *
        r ^ (p / (p - 1) - 1) / base n p a c r)) r := by
  have hp0 := zero_lt_one.trans hp
  have hb := base_pos hp hn ha hc hr
  have hq := Real.hasDerivAt_rpow_const (x := r) (p := p / (p - 1))
    (Or.inr (exponent_gt_one hp).le)
  have hd : HasDerivAt (base n p a c)
      (scale n p a c * (p / (p - 1) * r ^ (p / (p - 1) - 1))) r :=
    (hq.const_mul (scale n p a c)).const_add 1
  have hα : (n - p) / p * (p / (p - 1)) = (n - p) / (p - 1) := by
    rw [div_mul_div_comm, mul_comm p (p - 1), mul_div_mul_right _ _ hp0.ne']
  refine ((hd.rpow_const (p := -((n - p) / p)) (Or.inl hb.ne')).const_mul a).congr_deriv ?_
  unfold profile
  rw [Real.rpow_sub_one hb.ne', ← hα]
  ring

theorem deriv_zero (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c) :
    deriv (profile n p a c) 0 = 0 := by
  rw [(profile_deriv hp hn ha hc le_rfl).deriv,
    Real.zero_rpow (sub_pos.mpr (exponent_gt_one hp)).ne', mul_zero, zero_div, neg_zero]

private theorem abs_deriv (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c) (hr : 0 ≤ r) :
    |deriv (profile n p a c) r| =
      profile n p a c r * ((n - p) / (p - 1) * scale n p a c) *
        r ^ (p / (p - 1) - 1) / base n p a c r := by
  have hd := mul_pos (div_pos (sub_pos.mpr hn) (sub_pos.mpr hp)) (scale_pos hp hn ha hc)
  rw [(profile_deriv hp hn ha hc hr).deriv, abs_neg]
  exact abs_of_nonneg (div_nonneg
    (mul_nonneg (mul_pos (profile_pos hp hn ha hc hr) hd).le (Real.rpow_nonneg hr _))
    (base_pos hp hn ha hc hr).le)

theorem abs_deriv_div (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c) (hr : 0 ≤ r) :
    |deriv (profile n p a c) r| / profile n p a c r =
      (n - p) / (p - 1) * scale n p a c * r ^ (p / (p - 1) - 1) / base n p a c r := by
  rw [abs_deriv hp hn ha hc hr, div_right_comm, mul_assoc (profile n p a c r),
    mul_div_cancel_left₀ _ (profile_pos hp hn ha hc hr).ne']

theorem radius_identity (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c) (hr : 0 ≤ r) :
    (a / profile n p a c r) ^ (p / (n - p)) - 1 =
      scale n p a c * r ^ (p / (p - 1)) := by
  have hb := base_pos hp hn ha hc hr
  have he : (n - p) / p * (p / (n - p)) = 1 := by
    rw [div_mul_div_comm, mul_comm p (n - p),
      div_self (mul_ne_zero (sub_pos.mpr hn).ne' (zero_lt_one.trans hp).ne')]
  rw [profile, div_mul_eq_div_div, div_self ha.ne', one_div, Real.rpow_neg hb.le,
    inv_inv, ← Real.rpow_mul hb.le, he, Real.rpow_one, base]
  ring

private theorem scale_power (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c) :
    ((n - p) / (p - 1) * scale n p a c) ^ p =
      c / n * a ^ (n * p / (n - p) - p) * ((n - p) / (p - 1) * scale n p a c) := by
  have hd := sub_pos.mpr hp
  have hnp := sub_pos.mpr hn
  have hcn := div_pos hc ((zero_lt_one.trans hp).trans hn)
  have hpos := mul_pos (div_pos hnp hd) (scale_pos hp hn ha hc)
  have he : ((n - p) / (p - 1) * scale n p a c) ^ (p - 1) =
      c / n * a ^ (n * p / (n - p) - p) := by
    unfold scale
    rw [← mul_assoc, ← mul_assoc, div_mul_div_comm, mul_comm (p - 1) (n - p),
      div_self (mul_ne_zero hnp.ne' hd.ne'), one_mul,
      Real.mul_rpow (Real.rpow_nonneg hcn.le _) (Real.rpow_nonneg ha.le _),
      ← Real.rpow_mul hcn.le, ← Real.rpow_mul ha.le,
      div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne', Real.rpow_one]
  rw [← he, ← Real.rpow_add_one hpos.ne', sub_add_cancel]

private theorem profile_power (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c)
    (hr : 0 ≤ r) :
    profile n p a c r ^ (n * p / (n - p)) =
      profile n p a c r ^ p * (a ^ (n * p / (n - p) - p) / base n p a c r ^ p) := by
  have hp0 := zero_lt_one.trans hp
  have hnp := sub_pos.mpr hn
  have hb := base_pos hp hn ha hc hr
  have hu := profile_pos hp hn ha hc hr
  have he : -((n - p) / p) * (n * p / (n - p) - p) = -p := by
    have h : (n - p) / p * (n * p / (n - p)) = n := by field_simp
    rw [neg_mul, mul_sub, h, div_mul_cancel₀ _ hp0.ne']
    ring
  have hd : profile n p a c r ^ (n * p / (n - p) - p) =
      a ^ (n * p / (n - p) - p) / base n p a c r ^ p := by
    unfold profile
    rw [Real.mul_rpow ha.le (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le,
      he, Real.rpow_neg hb.le, div_eq_mul_inv _ (base n p a c r ^ p)]
  rw [← hd, ← Real.rpow_add hu, add_comm p _, sub_add_cancel]

/-- Equation (criticalF) for the radial profile of Theorem 1.5. -/
theorem criticalF (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c) (hr : 0 ≤ r) :
    |deriv (profile n p a c) r| ^ p =
      c * (n - p) / (n * (p - 1)) * profile n p a c r ^ (n * p / (n - p)) *
        ((a / profile n p a c r) ^ (p / (n - p)) - 1) := by
  have hd := sub_pos.mpr hp
  have hb := base_pos hp hn ha hc hr
  have hu := profile_pos hp hn ha hc hr
  have hk := mul_pos (div_pos (sub_pos.mpr hn) hd) (scale_pos hp hn ha hc)
  have hq : (p / (p - 1) - 1) * p = p / (p - 1) := by
    rw [div_sub_one hd.ne', show p - (p - 1) = 1 by ring, div_mul_eq_mul_div, one_mul]
  have ht := Real.rpow_nonneg hr (p / (p - 1) - 1)
  rw [abs_deriv hp hn ha hc hr, Real.div_rpow (mul_nonneg (mul_pos hu hk).le ht) hb.le,
    Real.mul_rpow (mul_pos hu hk).le ht, Real.mul_rpow hu.le hk.le,
    ← Real.rpow_mul hr, hq, scale_power hp hn ha hc,
    radius_identity hp hn ha hc hr, profile_power hp hn ha hc hr,
    ← div_mul_div_comm c n (n - p) (p - 1)]
  ring

/-- The critical normalization commutes with the explicit profile, with
the maximum multiplied by the same factor. -/
theorem profile_normalization (hp : 1 < p) (hn : p < n) (ha : 0 < a) (hc : 0 < c) :
    let t := c ^ (1 / (n * p / (n - p) - p))
    ∀ r : ℝ, profile n p (t * a) 1 r = t * profile n p a c r := by
  let q := n * p / (n - p)
  let t := c ^ (1 / (q - p))
  have hp0 := zero_lt_one.trans hp
  have hn0 := hp0.trans hn
  have hq : p < q := by
    apply (lt_div_iff₀ (sub_pos.mpr hn)).mpr
    nlinarith
  have ht : 0 < t := Real.rpow_pos_of_pos hc _
  have htc : t ^ ((q-p)/(p-1)) = c ^ (1/(p-1)) := by
    unfold t
    rw [← Real.rpow_mul hc.le, ← mul_div_assoc, div_mul_cancel₀ _ (sub_pos.mpr hq).ne']
  have hs : scale n p (t*a) 1 = scale n p a c := by
    change (p-1)/(n-p) * (1/n) ^ (1/(p-1)) * (t*a) ^ ((q-p)/(p-1)) =
      (p-1)/(n-p) * (c/n) ^ (1/(p-1)) * a ^ ((q-p)/(p-1))
    rw [Real.mul_rpow ht.le ha.le, htc, Real.div_rpow hc.le hn0.le,
      Real.div_rpow zero_le_one hn0.le, Real.one_rpow]
    ring
  change ∀ r : ℝ, profile n p (t*a) 1 r = t * profile n p a c r
  intro r
  unfold profile base
  rw [hs, mul_assoc]

end PLaplace.CriticalBubble

end
