module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section


/-!
# Pointwise Picone inequality

The differential of the test function `t^p u^(1-p)` is evaluated against
the flux of `u`. Both the estimate and the scalar reduction allow vanishing
gradients, including in the singular range `1 < p < 2`.
-/

namespace PLaplace.Picone
noncomputable section
open scoped InnerProductSpace

private theorem young_scaled {p x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p * x ^ (p-1) * y + (1-p) * x ^ p ≤ y ^ p := by
  have h := Real.young_inequality_of_nonneg hy (Real.rpow_nonneg hx (p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  have hq : (p-1) * (p / (p-1)) = p := mul_div_cancel₀ p (sub_pos.mpr hp).ne'
  rw [← Real.rpow_mul hx, hq, div_div_eq_mul_div,
    ← add_div, le_div_iff₀ (show 0 < p by linarith)] at h
  linarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem picone_bound (p u t : ℝ) (hp : 1 < p) (hu : 0 < u) (ht : 0 ≤ t) (a b : F) :
    ‖a‖ ^ (p-2) * ⟪a, (p * t ^ (p-1) * u ^ (1-p)) • b +
      (t ^ p * ((1-p) * u ^ (-p))) • a⟫_ℝ ≤ ‖b‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have ha := norm_nonneg a
  have h₁ : ‖a‖ ^ (p-1) = ‖a‖ ^ (p-2) * ‖a‖ := by
    convert Real.rpow_add_one' (y := p-2) ha (by linarith) using 2
    ring
  have h₂ : ‖a‖ ^ p = ‖a‖ ^ (p-1) * ‖a‖ := by
    convert Real.rpow_add_one' (y := p-1) ha (by linarith) using 2
    ring
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_mul_norm]
  calc
    _ ≤ ‖a‖ ^ (p-2) * (p * t ^ (p-1) * u ^ (1-p) * (‖a‖ * ‖b‖) +
          t ^ p * ((1-p) * u ^ (-p)) * (‖a‖ * ‖a‖)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left
          (real_inner_le_norm a b) (by positivity)) le_rfl) (Real.rpow_nonneg ha _)
    _ = p * (‖a‖ * t / u) ^ (p-1) * ‖b‖ + (1-p) * (‖a‖ * t / u) ^ p := by
      simp only [Real.div_rpow (mul_nonneg ha ht) hu.le, Real.mul_rpow ha ht,
        show 1-p = -(p-1) by ring, Real.rpow_neg hu.le, h₂, h₁]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ ‖b‖ ^ p := young_scaled hp (by positivity) (norm_nonneg b)

end
end PLaplace.Picone
