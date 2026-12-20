module

public import PLaplaceComparison.FieldCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section


/-! # Chain rule for the p-Laplacian with a decreasing profile -/

namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)

variable {y : E} {v : E → ℝ} {U : ℝ → ℝ}

theorem dq_comp (hg : ∀ i j, ContDiffAt ℝ 1 (d.g i j) y)
    (hv : ContDiffAt ℝ 2 v y) (hu : ContDiffAt ℝ 2 U (v y)) (a : E) :
    part a (d.Q (U ∘ v)) y = 2*deriv U (v y)*deriv (deriv U) (v y)*part a v y*d.Q v y +
      deriv U (v y)^2 * part a (d.Q v) y := by
  have hv₁ : ContDiffAt ℝ 1 v y := hv.of_le (by norm_num)
  have hu₁ : ContDiffAt ℝ 1 U (v y) := hu.of_le (by norm_num)
  have he : d.Q (U ∘ v) =ᶠ[𝓝 y] fun z => deriv U (v z)^2 * d.Q v z := by
    filter_upwards [hv₁.eventually (by simp),
      hv.continuousAt.eventually (hu₁.eventually (by simp))] with z hvz huz
    exact d.q_comp hvz huz
  have hdu : ContDiffAt ℝ 1 (deriv U) (v y) := part_regularAt (n:=1) hu 1
  have h := ((part_curveAt (hdu.comp y hv₁) a).fun_pow 2).mul
    (part_curveAt (d.q_reg hg hv) a)
  have ht := (part_curveAt (((hdu.comp y hv₁).pow 2).mul (d.q_reg hg hv)) a).unique h
  simp only [part_comp hv₁ hdu,zero_smul,add_zero,Function.comp_apply] at ht
  unfold part at he ⊢ ht
  rw [he.fderiv_eq,ht]
  push_cast
  ring

theorem drift_comp (hg : ∀ i j, ContDiffAt ℝ 1 (d.g i j) y)
    (hv : ContDiffAt ℝ 2 v y) (hu : ContDiffAt ℝ 2 U (v y)) :
    d.drift (U ∘ v) y = 2 * deriv U (v y)^2 * deriv (deriv U) (v y) * d.Q v y ^ 2 +
      deriv U (v y)^3 * d.drift v y := by
  let u := deriv U (v y)
  let k := deriv (deriv U) (v y)
  let W := d.Q v y
  have h (i : Option ι) :
      (∑ j, d.g i j y * part (d.e j) (U ∘ v) y) =
      u * ∑ j, d.g i j y * part (d.e j) v y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [part_comp (hv.of_le (by norm_num)) (hu.of_le (by norm_num))]
    unfold u
    ring
  let q (i : Option ι) := (∑ j, d.g i j y * part (d.e j) v y) * part (d.e i) v y
  have hq : (∑ i, q i) = d.Q v y := by
    unfold q Q
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = 2*u^2*k*W * (∑ i, q i) + u^3 * d.drift v y := by
      unfold drift
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [h,d.dq_comp hg hv hu]
      unfold q W u k
      ring
    _ = _ := by rw [hq]; unfold W u k; ring

theorem negative_power {a w : ℝ} (_ha : a < 0) (hw : 0 < w) (p : ℝ) :
    (a^2*w)^(p/2-1) = |a|^(p-2)*w^(p/2-1) := by
  rw [Real.mul_rpow (sq_nonneg _) hw.le, ← sq_abs a, ← Real.rpow_natCast_mul (abs_nonneg a)]
  push_cast
  ring_nf

theorem pOp_comp {p : ℝ} (hg : ∀ i j, ContDiffAt ℝ 1 (d.g i j) y)
    (hv : ContDiffAt ℝ 2 v y) (hu : ContDiffAt ℝ 2 U (v y))
    (ha : deriv U (v y) < 0) (hw : 0 < d.Q v y) :
    d.pOp p (U ∘ v) y =
      -|deriv U (v y)|^(p-1) * d.pOp p v y +
      (p-1) * |deriv U (v y)|^(p-2) * deriv (deriv U) (v y) * d.Q v y ^ (p/2) := by
  unfold pOp
  rw [d.q_comp (hv.of_le (by norm_num)) (hu.of_le (by norm_num)),d.lap_comp hv hu,
    d.drift_comp hg hv hu]
  have habs : 0 < |deriv U (v y)| := abs_pos.mpr ha.ne
  have hprod : 0 < deriv U (v y)^2 * d.Q v y := mul_pos (sq_pos_of_ne_zero ha.ne) hw
  have h1 : |deriv U (v y)|^(p-1) = |deriv U (v y)|^(p-2) * (-deriv U (v y)) := by
    rw [show p-1 = p-2+1 by ring, Real.rpow_add_one habs.ne', abs_of_neg ha]
  have h2 : d.Q v y ^ (p/2) = d.Q v y ^ (p/2-1) * d.Q v y := by
    rw [Real.rpow_sub_one hw.ne', div_mul_cancel₀ _ hw.ne']
  rw [show p/2-2 = p/2-1-1 by ring, Real.rpow_sub_one hprod.ne' (p/2-1),
    Real.rpow_sub_one hw.ne' (p/2-1),negative_power ha hw,h1,h2]
  field_simp [ha.ne, hw.ne']
  ring

end
end PLaplace.Normal.LocalData
