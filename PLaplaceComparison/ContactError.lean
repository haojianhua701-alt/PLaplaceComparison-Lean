module

public import PLaplaceComparison.RegularPoint
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-!
# Uniform error in the contact inequality

First control the powers of the squared gradient near one. After the
tangential trace inequality the remaining terms split into multiples
of w - 1, w^(1-p/2) - w and the normal second derivative a.
-/

namespace PLaplace.Normal
open Set

theorem contact_power_error (q : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w ∈ Icc (1/2 : ℝ) (3/2), |w^q-w| ≤ L*|w-1| := by
  let I := Icc (1/2 : ℝ) (3/2)
  have h1 : (1:ℝ) ∈ I := by unfold I; constructor <;> norm_num
  have hpos (x : ℝ) (hx : x ∈ I) : 0 < x :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx.1
  let F := fun x : ℝ => q * x^(q-1) - 1
  have hF : ContinuousOn F I :=
    (continuousOn_const.mul (continuousOn_id.rpow_const
      (fun x hx => Or.inl (hpos x hx).ne'))).sub continuousOn_const
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn ⟨1,h1⟩ hF.norm
  have hd (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt (fun y : ℝ => y^q-y) (F x) I x :=
    ((Real.hasDerivAt_rpow_const (p := q) (Or.inl (hpos x hx).ne')).sub
      (hasDerivAt_id' x)).hasDerivWithinAt
  refine ⟨‖F t‖, norm_nonneg _, ?_⟩
  intro w hw
  have hv := (convex_Icc (1/2 : ℝ) (3/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun _ hx => ht hx) h1 hw
  simpa only [Real.one_rpow, sub_self, sub_zero, Real.norm_eq_abs] using hv

private theorem contact_coefficients
    (p m : ℝ) (hp : 1 < p) (hm : 0 < m) (D : ℝ) (hD : 0 ≤ D)
    (w h h' B B' K : ℝ) (hw : w ∈ Icc (1/2 : ℝ) (3/2))
    (hh : |h| ≤ D) (hd : |h'| ≤ D) (hb : |B| ≤ D) (hbd : |B'| ≤ D)
    (hk : |K| ≤ D) :
    |-m*K^2 + h'*(w+1) + 2*h/m*h| ≤ m*D^2 + D*3 + 2*D/m*D ∧
    |B'*w + 2*h/m*B| ≤ D*2 + 2*D/m*D ∧
    |p*(h-B)*w - 2*h/m*(p-1)| ≤ p*(D+D)*2 + 2*D/m*(p-1) := by
  have hw' : |w| ≤ 2 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hw1 : |w+1| ≤ 3 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hhB : |h-B| ≤ D+D := (abs_sub _ _).trans (add_le_add hh hb)
  have h2 : |2*h/m| ≤ 2*D/m := by
    rw [abs_div,abs_mul,abs_of_pos hm,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hm.le
  have HP := zero_lt_one.trans hp
  refine ⟨(abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_), (abs_add_le _ _).trans (add_le_add ?_ ?_),
    (abs_sub _ _).trans (add_le_add ?_ ?_)⟩
  · rw [abs_mul,abs_neg,abs_of_pos hm,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hk 2) hm.le
  · rw [abs_mul]
    exact mul_le_mul hd hw1 (abs_nonneg _) hD
  · rw [abs_mul]
    exact mul_le_mul h2 hh (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul hbd hw' (abs_nonneg _) hD
  · rw [abs_mul]
    exact mul_le_mul h2 hb (abs_nonneg _) (by positivity)
  · rw [abs_mul,abs_mul,abs_of_pos HP]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hhB HP.le) hw' (abs_nonneg _) (by positivity)
  · rw [abs_mul,abs_of_pos (sub_pos.mpr hp)]
    exact mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hp.le)

private theorem contact_three_terms (A B E x y z a b c L : ℝ) (ha : |A| ≤ a)
    (hb : |B| ≤ b) (hc : |E| ≤ c) (hL : 0 ≤ L) (hy : |y| ≤ L*|x|) :
    -(a+b*L+c)*(|x|+|z|) ≤ A*x + B*y + E*z := by
  have h1 : |A*x| ≤ a*|x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have h2 : |B*y| ≤ b*(L*|x|) := by
    rw [abs_mul]; exact mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb)
  have h3 : |E*z| ≤ c*|z| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have h4 : 0 ≤ (a+b*L)*|z| :=
    mul_nonneg (add_nonneg ((abs_nonneg _).trans ha)
      (mul_nonneg ((abs_nonneg _).trans hb) hL)) (abs_nonneg _)
  have h5 := mul_nonneg ((abs_nonneg _).trans hc) (abs_nonneg x)
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1,(abs_le.mp h3).1,h4,h5]

theorem contact_error (p m : ℝ) (hp : 1 < p) (hm : 0 < m) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w a h h' B B' K : ℝ),
      w ∈ Icc (1/2 : ℝ) (3/2) → |h| ≤ D → |h'| ≤ D → |B| ≤ D →
      |B'| ≤ D → |K| ≤ D →
      -(m*K^2)*w + h'*w^2 + B'*(w^(2-p/2)-w^2) + p*(h-B)*w*a +
        2*h/m*(h*w+B*(w^(1-p/2)-w)-(p-1)*a)-h^2/m ≥
      h^2/m+h'-m*K^2-C*(|w-1|+|a|) := by
  obtain ⟨L,hL,hpow⟩ := contact_power_error (1-p/2)
  have HP := zero_lt_one.trans hp
  have HP' := sub_pos.mpr hp
  refine ⟨(m*D^2+D*3+2*D/m*D) + (D*2+2*D/m*D)*L + (p*(D+D)*2+2*D/m*(p-1)),
    by positivity, ?_⟩
  intro w a h h' B B' K hw hh hd hb hbd hk
  obtain ⟨h1,h2,h3⟩ := contact_coefficients p m hp hm D hD w h h' B B' K hw hh hd hb hbd hk
  have he := contact_three_terms _ _ _ _ _ a _ _ _ L h1 h2 h3 hL (hpow w hw)
  have hw' : 0 < w := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hw.1
  rw [show 2-p/2 = (1-p/2)+1 by ring, Real.rpow_add_one hw'.ne']
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end PLaplace.Normal
