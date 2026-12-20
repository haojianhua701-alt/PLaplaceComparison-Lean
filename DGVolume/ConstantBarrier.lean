module

public import StrictBarrier

@[expose] public section

/-! # Constant right hand sides in the radial comparison integral

Homogeneity in the constant and strict comparison of model curvatures
give a single lower bound for all K R ≤ 1, including the flat model.
The growth of f(s) / s^(p-1) then bounds the heights of the solutions.
-/

noncomputable section
namespace PLaplace.WeakRay
open Set Filter Topology MeasureTheory Existence

variable {m : ℕ} {p K R A θ : ℝ} {f : ℝ → ℝ}

theorem constant_barrier_homogeneous (m : ℕ) (p : ℝ)
    (hK : 0 ≤ K) (hR : 0 < R) (hA : 0 ≤ A) :
    barrier m p K (fun _ => A) R =
      barrier m p K (fun _ => 1) R * A ^ (1/(p-1)) := by
  obtain ⟨_,_,hb⟩ := flux_bounds m hK hR (h := fun _ => 1)
    continuousOn_const (fun _ _ => zero_le_one)
  rw [barrier_eq_double_integral,barrier_eq_double_integral,
    ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hR.le]
  intro t ht
  have hn := (hb t ht).1
  have he : flux m K (fun _ => 1) t = ∫ x in (0:ℝ)..t,
      (weight K x / weight K t)^m * 1 := by
    rw [flux,primitive,← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [div_pow,div_mul_eq_mul_div]
  rw [he] at hn
  simp only [mul_one] at hn ⊢
  rw [intervalIntegral.integral_mul_const,Real.mul_rpow hn hA]

theorem constant_barrier_pos (hm : 0 < m) (hp : 1 < p) (hK : 0 ≤ K) (hR : 0 < R) :
    0 < barrier m p K (fun _ => 1) R := by
  have hk : K < K + 1 := lt_add_one _
  have hn := (barrier_spec m hp (hK.trans hk.le) hR (h := fun _ => 1)
    continuousOn_const (fun _ _ => zero_le_one)).2.2.2.2.2.1 R (right_mem_Icc.mpr hR.le)
  exact hn.trans_lt (barrier_strict hm hp hK hk hR continuousOn_const
    (fun _ _ => zero_lt_one))

/-- A lower bound uniform in the full range of admissible curvatures. -/
theorem constant_barrier_lower (hm : 0 < m) (hp : 1 < p) (hR : 0 < R) :
    ∃ C > 0, ∀ K : ℝ, 0 ≤ K → K * R ≤ 1 → ∀ A : ℝ, 0 < A →
      C * A ^ (1/(p-1)) ≤ barrier m p K (fun _ => A) (R/2) := by
  have hk := div_pos (show (0:ℝ) < 2 by norm_num) hR
  refine ⟨_,constant_barrier_pos hm hp hk.le (half_pos hR),?_⟩
  intro K hK hKR A hA
  have hlt : K < 2/R := (lt_div_iff₀ hR).mpr (hKR.trans_lt (by norm_num))
  rw [← constant_barrier_homogeneous m p hk.le (half_pos hR) hA.le]
  exact (barrier_strict hm hp hK hlt (half_pos hR) continuousOn_const (fun _ _ => hA)).le

/-- The radius bound on a constant-source barrier yields an absolute
height bound when f(s) / s^(p-1) tends to infinity. -/
theorem constant_barrier_bound (hm : 0 < m) (hp : 1 < p) (hR : 0 < R)
    (hθ : 0 < θ) (hH : Tendsto (Scale.H f p) atTop atTop)
    (hf : ∀ s > 0, 0 < f s) :
    ∃ D : ℝ, ∀ K : ℝ, 0 ≤ K → K * R ≤ 1 → ∀ b : ℝ, 0 < b →
      barrier m p K (fun _ => f (θ*b)) (R/2) ≤ b → b ≤ D := by
  obtain ⟨C,hC,hbound⟩ := constant_barrier_lower hm hp hR
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (hH.eventually (eventually_gt_atTop ((1/(θ*C)) ^ (p-1))))
  refine ⟨T/θ,?_⟩
  intro K hK hKR b hb hbar
  have hs := mul_pos hθ hb
  have hfs := hf _ hs
  have h1 := (hbound K hK hKR _ hfs).trans hbar
  have h2 : f (θ*b) ^ ((p-1)⁻¹) ≤ b/C := by
    rw [one_div,mul_comm C] at h1
    exact (le_div_iff₀ hC).mpr h1
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hfs.le _) h2 (sub_pos.mpr hp).le
  rw [Real.rpow_inv_rpow hfs.le (sub_pos.mpr hp).ne'] at h3
  have h4 : Scale.H f p (θ*b) ≤ (1/(θ*C)) ^ (p-1) := by
    unfold Scale.H
    refine (div_le_div_of_nonneg_right h3 (Real.rpow_nonneg hs.le _)).trans_eq ?_
    rw [← Real.div_rpow (div_pos hb hC).le hs.le,show b/C/(θ*b) = 1/(θ*C) by field_simp]
  apply (le_div_iff₀ hθ).mpr
  rw [mul_comm]
  exact (lt_of_not_ge (fun ht => (hT _ ht).not_ge h4)).le

end PLaplace.WeakRay
