module

public import GreenTail

@[expose] public section

/-!
# Shape of the Green-coordinate weight

Let G be the tail integral and D = S^(1−β)/C. Both vanish at infinity.
Comparison of their derivatives gives
  (β − C⁻²) G < D < β G.
Thus D/G increases with radius and the shape pβ G/D decreases.
-/

noncomputable section
namespace PLaplace.Green
open Set Filter Topology Flux

variable {p K β r : ℝ}

/-- The coefficient −x W'(x)/W(x) expressed in terms of the radius,
where x = G(r) and W(x) = S(r)^(pβ). -/
def shape (p K β r : ℝ) : ℝ :=
  p * β * tail K β r * S K r ^ (β-1) * C K r

/-- Dividing the radial derivative of the weight by the radial derivative
of x gives its derivative with respect to x. -/
theorem shape_eq_deriv (p : ℝ) (hK : 0 < K) (hβ : 0 < β) (hr : 0 < r) :
    shape p K β r = -tail K β r *
      (deriv (fun t => S K t ^ (p*β)) r / deriv (tail K β) r) / (S K r ^ (p*β)) := by
  have hs := s_pos hK hr
  have hx := Real.rpow_pos_of_pos hs (p*β)
  have hy := Real.rpow_pos_of_pos hs β
  have hw := (s_deriv hK r).rpow_const (p := p*β) (Or.inl hs.ne')
  rw [shape, (tail_deriv hK hβ hr).deriv, hw.deriv, Real.rpow_sub_one hs.ne' β,
    Real.rpow_sub_one hs.ne' (p*β), Real.rpow_neg hs.le]
  field_simp

private def D (K β r : ℝ) : ℝ := S K r ^ (-β) * (S K r / C K r)

private theorem D_pos (β : ℝ) (hK : 0 < K) (hr : 0 < r) : 0 < D K β r :=
  mul_pos (Real.rpow_pos_of_pos (s_pos hK hr) _) (div_pos (s_pos hK hr) (c_pos K r))

private theorem D_zero (hK : 0 < K) (hβ : 0 < β) : Tendsto (D K β) atTop (𝓝 0) := by
  have hs : Tendsto (fun t => S K t / C K t) atTop (𝓝 K⁻¹) := by
    simpa only [inv_div] using (Hyperbolic.shape_limit hK).inv₀ hK.ne'
  change Tendsto (fun t => S K t ^ (-β) * (S K t / C K t)) atTop (𝓝 0)
  simpa only [zero_mul] using (tail_weight_decay hK hβ).mul hs

private theorem D_deriv (β : ℝ) (hK : 0 < K) (hr : 0 < r) :
    HasDerivAt (D K β) ((1 / C K r ^ 2 - β) * S K r ^ (-β)) r := by
  have hs := s_pos hK hr
  have hc := c_pos K r
  have he : C K r * C K r - S K r * (K^2 * S K r) = 1 := by
    have h : S K r * (K^2 * S K r) = Real.sinh (K*r)^2 := by
      unfold S
      field_simp
    rw [h, ← sq, C, Real.cosh_sq_sub_sinh_sq]
  have hq : HasDerivAt (fun t => S K t / C K t) (1 / C K r ^ 2) r := by
    have hd := (s_deriv hK r).fun_div (c_deriv hK r) hc.ne'
    rw [he] at hd
    exact hd
  have hd := ((s_deriv hK r).rpow_const (p := -β) (Or.inl hs.ne')).fun_mul hq
  refine hd.congr_deriv ?_
  rw [Real.rpow_sub_one hs.ne' (-β)]
  field_simp
  ring

private theorem D_bounds (hK : 0 < K) (hβ : 0 < β) (hr : 0 < r) :
    (β - 1 / C K r ^ 2) * tail K β r < D K β r ∧ D K β r < β * tail K β r := by
  constructor
  · let b := β - 1 / C K r ^ 2
    have hd (t : ℝ) (ht : r ≤ t) :=
      (D_deriv β hK (hr.trans_le ht)).fun_sub
        ((tail_deriv hK hβ (hr.trans_le ht)).const_mul b)
    have hl := (D_zero hK hβ).sub ((tail_zero K β).const_mul b)
    rw [mul_zero, sub_zero] at hl
    apply sub_pos.mp
    refine positive_of_decay (r := r) (F := fun t => D K β t - b * tail K β t) hd ?_ hl
    intro t ht
    have hc : C K r < C K t := Real.cosh_strictMonoOn
      (mul_pos hK hr).le (mul_pos hK (hr.trans ht)).le (mul_lt_mul_of_pos_left ht hK)
    have hlt : 1 / C K t ^ 2 < 1 / C K r ^ 2 :=
      one_div_lt_one_div_of_lt (pow_pos (c_pos K r) 2)
        (pow_lt_pow_left₀ hc (c_pos K r).le two_ne_zero)
    have hs := Real.rpow_pos_of_pos (s_pos hK (hr.trans ht)) (-β)
    unfold b
    linarith only [mul_lt_mul_of_pos_right hlt hs]
  · have hd (t : ℝ) (ht : r ≤ t) :=
      ((tail_deriv hK hβ (hr.trans_le ht)).const_mul β).fun_sub
        (D_deriv β hK (hr.trans_le ht))
    have hl := ((tail_zero K β).const_mul β).sub (D_zero hK hβ)
    rw [mul_zero, sub_zero] at hl
    apply sub_pos.mp
    refine positive_of_decay (r := r) (F := fun t => β * tail K β t - D K β t) hd ?_ hl
    intro t ht
    have hs := Real.rpow_pos_of_pos (s_pos hK (hr.trans ht)) (-β)
    have hc := one_div_pos.mpr (pow_pos (c_pos K t) 2)
    linarith only [mul_pos hc hs]

private theorem ratio_increases (hK : 0 < K) (hβ : 0 < β) :
    StrictMonoOn (fun r => D K β r / tail K β r) (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) :=
    (D_deriv β hK ht).fun_div (tail_deriv hK hβ ht) (tail_pos hK hβ ht).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ ht => (hd _ ht).continuousAt.continuousWithinAt
  intro t ht
  have ht' : 0 < t := interior_subset ht
  rw [(hd t ht').deriv]
  apply div_pos _ (pow_pos (tail_pos hK hβ ht') 2)
  have hs := Real.rpow_pos_of_pos (s_pos hK ht') (-β)
  linarith only [mul_lt_mul_of_pos_right (D_bounds hK hβ ht').1 hs]

private theorem shape_eq (p β : ℝ) (hK : 0 < K) (hr : 0 < r) :
    shape p K β r = p * β / (D K β r / tail K β r) := by
  have hs := s_pos hK hr
  unfold shape D
  rw [Real.rpow_sub_one hs.ne' β, Real.rpow_neg hs.le, div_div_eq_mul_div]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The shape of the model weight strictly exceeds the exponent p. -/
theorem shape_gt (hp : 0 < p) (hK : 0 < K) (hβ : 0 < β) (hr : 0 < r) :
    p < shape p K β r := by
  rw [shape_eq p β hK hr, lt_div_iff₀ (div_pos (D_pos β hK hr) (tail_pos hK hβ hr))]
  exact mul_lt_mul_of_pos_left
    ((div_lt_iff₀ (tail_pos hK hβ hr)).mpr (D_bounds hK hβ hr).2) hp

/-- The shape decreases in r, hence increases in the Green coordinate. -/
theorem shape_antitone (hp : 0 < p) (hK : 0 < K) (hβ : 0 < β) :
    StrictAntiOn (shape p K β) (Ioi 0) := by
  intro s hs t ht hst
  rw [shape_eq p β hK ht, shape_eq p β hK hs]
  exact div_lt_div_of_pos_left (mul_pos hp hβ)
    (div_pos (D_pos β hK hs) (tail_pos hK hβ hs)) (ratio_increases hK hβ hs ht hst)

end PLaplace.Green
