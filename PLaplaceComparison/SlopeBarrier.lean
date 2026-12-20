module

public import PLaplaceComparison.TailBound

@[expose] public section


/-!
# The height drop and the product of area radius and speed

The derivative of S Y contains a geometric term and a forcing term.
Above the dimension the geometric term alone controls the drop.
In the borderline case the same conclusion follows from a positive
lower bound on the ratio of the forcing to the speed power.
-/

namespace PLaplace.Hyperbolic
open Set Flux

variable {m : ℕ} {p K : ℝ} {f U Y : ℝ → ℝ}
    (h : Radial m p (S K) f U Y) (hk : 0 < K)

include h hk

theorem area_speed_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => S K t * Y t)
      (S K r * f (U r) / ((p-1) * Y r ^ (p-2)) +
        (1 - (m:ℝ)/(p-1)) * C K r * Y r) r := by
  have hp := sub_pos.mpr h.hp
  have hy := speed_pos h hk hr
  have hs := s_pos hk hr
  have hyp := Real.rpow_pos_of_pos hy (p-1)
  convert (s_deriv hk r).mul (speed_deriv h hk hr) using 1
  rw [show p-2 = p-1-1 by ring, Real.rpow_sub_one hy.ne']
  field_simp
  ring

private theorem drop_of_derivative {r c : ℝ} (hr : 0 < r)
    (hbound : ∀ t ∈ Ioo 0 r, Y t ≤ c *
      (S K t * f (U t) / ((p-1) * Y t ^ (p-2)) +
        (1 - (m:ℝ)/(p-1)) * C K t * Y t)) :
    U 0 - U r ≤ c * (S K r * Y r) := by
  have hs : Continuous (S K) := continuous_iff_continuousAt.mpr
    (fun t => (s_deriv hk t).continuousAt)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 r) :=
    (h.du t ht.1).fun_add ((area_speed_deriv h hk ht.1).const_mul c)
  have hm : MonotoneOn (fun t => U t + c * (S K t * Y t)) (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (h.cu.add (continuousOn_const.mul (hs.continuousOn.mul h.cy))).mono
        Icc_subset_Ici_self
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(hd t ht).deriv]
    linarith only [hbound t ht]
  have hh := hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  simp only [h.pole, mul_zero, add_zero] at hh
  linarith only [hh]

theorem super_drop (hp : (m:ℝ)+1 < p) {r : ℝ} (hr : 0 < r) :
    U 0 - U r ≤ (p-1)/(p-1-(m:ℝ)) * (S K r * Y r) := by
  have hp' := sub_pos.mpr h.hp
  have hgap : 0 < p-1-(m:ℝ) := by linarith only [hp]
  have hc := div_pos hp' hgap
  have he : (p-1)/(p-1-(m:ℝ)) * (1 - (m:ℝ)/(p-1)) = 1 := by
    field_simp
  apply drop_of_derivative h hk hr
  intro t ht
  have hy := speed_pos h hk ht.1
  have hforce := div_pos (mul_pos (s_pos hk ht.1) (h.fpos _ (h.pos _ ht.1.le)))
    (mul_pos hp' (Real.rpow_pos_of_pos hy (p-2)))
  calc
    Y t ≤ C K t * Y t := le_mul_of_one_le_left hy.le (Real.one_le_cosh _)
    _ = (p-1)/(p-1-(m:ℝ)) * ((1 - (m:ℝ)/(p-1)) * C K t * Y t) := by
      rw [← mul_assoc, ← mul_assoc, he, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hforce.le) hc.le

theorem critical_drop (hp : p = (m:ℝ)+1) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hbar : ∀ t ∈ Ioo 0 r, δ * Y t ^ m ≤ S K t * f (U t)) :
    U 0 - U r ≤ (m:ℝ)/δ * (S K r * Y r) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.hm
  apply drop_of_derivative h hk hr
  intro t ht
  have hy := speed_pos h hk ht.1
  have hyp := pow_pos hy m
  rw [show p-2 = (m:ℝ)-1 by linarith only [hp], show p-1 = (m:ℝ) by linarith only [hp],
    Real.rpow_sub_one hy.ne', Real.rpow_natCast, div_self hm.ne', sub_self, zero_mul,
    zero_mul, add_zero]
  calc
    Y t = (m:ℝ)/δ * (δ * Y t ^ m / ((m:ℝ) * (Y t ^ m / Y t))) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hbar t ht)
        (mul_pos hm (div_pos hyp hy)).le) (div_pos hm hδ).le


end PLaplace.Hyperbolic
