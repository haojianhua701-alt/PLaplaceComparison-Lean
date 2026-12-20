module

public import PLaplaceComparison.Pohozaev
public import PLaplaceComparison.Euclidean

@[expose] public section


/-! The uniform bounds used in the Pohozaev argument. -/

namespace PLaplace.Pohozaev
open Set
noncomputable section
variable {m : ℕ} {p a q r : ℝ} {f U Y J : ℝ → ℝ}

theorem primitive_ratio (b : ℝ) (f J : ℝ → ℝ) (q : ℝ)
    (hJ : ∀ s > 0, HasDerivAt J (f s) s)
    (hs : ∀ s ∈ Ioc 0 b, s*f s ≤ q*J s) :
    AntitoneOn (fun s : ℝ => J s / s ^ q) (Ioc 0 b) := by
  have hd (s : ℝ) (hp : 0 < s) :
      HasDerivAt (fun x : ℝ => J x / x ^ q)
      ((f s * s ^ q - J s * (q * s ^ (q-1))) / (s ^ q)^2) s :=
    (hJ s hp).div (Real.hasDerivAt_rpow_const (Or.inl hp.ne'))
      (Real.rpow_pos_of_pos hp _).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
  · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt
  intro x hx
  have hi := interior_subset hx
  rw [(hd x hi.1).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply sub_nonpos.mpr
  calc
    f x * x ^ q = (x * f x) * x ^ (q-1) := by
      rw [Real.rpow_sub_one hi.1.ne']
      field_simp [hi.1.ne']

    _ ≤ q * J x * x ^ (q-1) := mul_le_mul_of_nonneg_right (hs x hi)
      (Real.rpow_nonneg hi.1.le _)
    _ = _ := by ring

theorem primitive_pos (h : Radial m p id f U Y) (hzero : J 0 = 0)
    (hc : Continuous J) (hJ : ∀ s > 0, HasDerivAt J (f s) s) (s : ℝ) (hs : 0 < s) :
    0 < J s ∧ J s ≤ s * f s := by
  obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope J f hs hc.continuousOn
    (fun t ht => hJ t ht.1)
  rw [hzero, sub_zero, sub_zero] at hx'
  rw [eq_div_iff hs.ne'] at hx'
  rw [← hx', mul_comm s]
  exact ⟨mul_pos (h.fpos x hx.1) hs, mul_le_mul_of_nonneg_right (h.fmono hx.1 hs hx.2.le) hs.le⟩

theorem Z_bound (h : Radial m p id f U Y) (hr : 0 < r) :
    Z m p U Y r ≤ 2 ^ m := by
  have hu := h.pos r hr.le
  have hy := h.speed_pos_of_euclidean hr
  have hz : Z m p U Y r = (r * Y r) ^ (p-1) / U r ^ (p-1) := by
    unfold Z E flux
    rw [Real.rpow_sub hr, Real.rpow_add_one hr.ne', Real.rpow_natCast,
      Real.mul_rpow hr.le hy.le, Real.rpow_sub_one hr.ne', Real.rpow_sub_one hu.ne']
    have hpr := Real.rpow_pos_of_pos hr p
    have hpu := Real.rpow_pos_of_pos hu p
    field_simp

  rw [hz]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hu _)).mpr (h.euclidean_dyadic hr)

theorem source_bound (h : Radial m p id f U Y) (hr : 0 < r)
    {C : ℝ} (hB : r ^ p * f (U r) ≤ C * U r ^ (p-1))
    (hrect : J (U r) ≤ U r * f (U r)) :
    r^(m+1) * J (U r) ≤ C * E m p U r := by
  have hu := h.pos r hr.le
  have hp := Real.rpow_pos_of_pos hr p
  have hi : r ^ p * J (U r) ≤ C * U r ^ p := by
    calc
      _ ≤ r ^ p * (U r * f (U r)) := mul_le_mul_of_nonneg_left hrect hp.le
      _ = (r ^ p * f (U r)) * U r := by ring
      _ ≤ C * U r ^ (p-1) * U r := mul_le_mul_of_nonneg_right hB hu.le
      _ = _ := by rw [Real.rpow_sub_one hu.ne']; field_simp
  unfold E
  rw [Real.rpow_sub hr, Real.rpow_add_one hr.ne', Real.rpow_natCast, pow_succ]
  have hrm : 0 < r ^ m * r := by positivity
  calc
    _ = (r ^ m * r / r ^ p) * (r ^ p * J (U r)) := by field_simp
    _ ≤ (r ^ m * r / r ^ p) * (C * U r ^ p) :=
      mul_le_mul_of_nonneg_left hi (div_pos hrm hp).le
    _ = _ := by ring

theorem uniform_E (h : Radial m p id f U Y) (hpq : p < q)
    (hcrit : ((m : ℝ) + 1 - p) * q = ((m : ℝ) + 1) * p)
    (hj : 0 < J (U 0))
    (hratio : AntitoneOn (fun s : ℝ => J s / s ^ q) (Ioc 0 (U 0)))
    {C : ℝ} (hc : 0 < C)
    (hA : ∀ r > 0, r^(m+1) * J (U r) ≤ C * E m p U r) :
    ∃ D > 0, ∀ r > 0, E m p U r ≤ D := by
  have hp := zero_lt_one.trans h.hp
  have hb := h.pos 0 le_rfl
  let d := J (U 0) / U 0 ^ q
  have hd : 0 < d := div_pos hj (Real.rpow_pos_of_pos hb _)
  have hex : 0 < q/p - 1 := sub_pos.mpr ((one_lt_div hp).mpr hpq)
  refine ⟨(C/d) ^ ((q/p-1)⁻¹), Real.rpow_pos_of_pos (div_pos hc hd) _, ?_⟩
  intro r hr
  have hu := h.pos r hr.le
  have he := E_pos h hr
  have hi : d * U r ^ q ≤ J (U r) :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hu _)).mp
      (hratio ⟨hu, h.euclidean_le hr⟩ ⟨hb,le_rfl⟩ (h.euclidean_le hr))
  have hpow : E m p U r ^ (q/p) = r^(m+1) * U r ^ q := by
    unfold E
    rw [Real.mul_rpow (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hu.le _),
        ← Real.rpow_mul hr.le, ← Real.rpow_mul hu.le,
        show ((m : ℝ)+1-p) * (q/p) = (m : ℝ)+1 by rw [← mul_div_assoc, hcrit, mul_div_cancel_right₀ _ hp.ne'],
        show p * (q/p) = q by field_simp,
        Real.rpow_add_one hr.ne', Real.rpow_natCast, pow_succ]
  apply (Real.rpow_le_rpow_iff he.le (by positivity) hex).mp
  rw [Real.rpow_inv_rpow (div_pos hc hd).le hex.ne', Real.rpow_sub_one he.ne']
  apply (div_le_div_iff₀ he hd).mpr
  rw [hpow]
  calc
    _ = r^(m+1) * (d * U r ^ q) := by ring
    _ ≤ r^(m+1) * J (U r) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ _ := hA r hr

theorem upper_P (h : Radial m p id f U Y) (hr : 0 < r) (ha : 0 < a)
    {C : ℝ} (hc : 0 < C) (hB : r * Y r ≤ C * U r)
    (hA : r^(m+1) * J (U r) ≤ C * E m p U r) :
    P m p a J U Y r ≤ (C * 2 ^ m + C) * E m p U r := by
  have hy := h.speed_pos_of_euclidean hr
  have hu := h.pos r hr.le
  have hp := zero_lt_one.trans h.hp
  have hf : 0 < flux m p Y r := by unfold flux; positivity
  have hZ := (div_le_iff₀ (E_pos h hr)).mp (Z_bound h hr)
  have ht : r^(m+1) * Y r ^ p ≤ C * (2 ^ m * E m p U r) := by
    calc
      _ = flux m p Y r * (r * Y r) := by
        unfold flux
        rw [Real.rpow_sub_one hy.ne', pow_succ]
        field_simp

      _ ≤ flux m p Y r * (C * U r) := mul_le_mul_of_nonneg_left hB hf.le
      _ = C * (flux m p Y r * U r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ hc.le
  have hk : (p-1)/p ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hkin := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ r^(m+1) * Y r ^ p by positivity)
  unfold P
  linarith only [ht, hkin, hA, mul_pos ha (mul_pos hf hu)]

end
end PLaplace.Pohozaev
