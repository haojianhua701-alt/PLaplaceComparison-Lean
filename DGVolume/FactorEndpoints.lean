module

public import FactorLength
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section
/-! # Endpoint restrictions on affine Green factors

A logarithmic derivative comparison excludes a vanishing intercept
at infinity. At the critical exponent the derivative of t exp(ω)
detects the precise slope threshold. In the remaining range the
Green integral extends continuously to the pole.
-/
noncomputable section
namespace PLaplace.Conformal
open MeasureTheory Set Filter Topology Flux Green

variable {K β a b l t : ℝ} {ω : ℝ → ℝ}

private theorem tail_bound (hk : 0 < K) (hβ : 0 < β) (ht : 0 < t) :
    β*K*tail K β t ≤ S K t ^ (-β) := by
  let G := tail K β
  let D := fun x => S K x ^ (-β) - β*K*G x
  have hd (x : ℝ) (hx : t ≤ x) : HasDerivAt D
      ((K - C K x / S K x) * (β * S K x ^ (-β))) x := by
    have hs := s_pos hk (ht.trans_le hx)
    refine (((s_deriv hk x).rpow_const (p := -β) (Or.inl hs.ne')).sub
      ((tail_deriv hk hβ (ht.trans_le hx)).const_mul (β*K))).congr_deriv ?_
    rw [Real.rpow_sub_one hs.ne']
    ring
  have hl : Tendsto D atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using
      (tail_weight_decay hk hβ).sub ((tail_zero K β).const_mul (β*K))
  apply sub_nonneg.mp
  refine (positive_of_decay hd ?_ hl).le
  intro x hx
  have hs := s_pos hk (ht.trans hx)
  have hc : K < C K x / S K x := by
    rw [lt_div_iff₀ hs,S,mul_div_cancel₀ _ hk.ne']
    exact Real.sinh_lt_cosh _
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hc) (mul_pos hβ (Real.rpow_pos_of_pos hs _))

private theorem increase {F D : ℝ → ℝ}
    (hd : ∀ x > 0, HasDerivAt F (D x) x) (hpos : ∀ x > 0, 0 ≤ D x) :
    MonotoneOn F (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  intro x hx
  rw [(hd x (interior_subset hx)).deriv]
  exact hpos x (interior_subset hx)

private theorem length_deriv (hc : ContDiffOn ℝ 2 ω (Ioi 0)) (ht : 0 < t) :
    HasDerivAt (lengthCoordinate (fun x => Real.exp (ω x))) (Real.exp (ω t)) t :=
  length_coordinate_derivative
    (fun _ hx => (hc.contDiffAt (Ioi_mem_nhds hx)).continuousAt.rexp.continuousWithinAt) ht

private theorem exp_deriv (hc : ContDiffOn ℝ 2 ω (Ioi 0)) (ht : 0 < t) :
    HasDerivAt (fun x => Real.exp (ω x)) (Real.exp (ω t) * deriv ω t) t :=
  ((hc.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt.exp

private theorem affine_deriv (hk : 0 < K) (hβ : 0 < β) (hc : ContDiffOn ℝ 2 ω (Ioi 0))
    (he : ∀ x > 0, transformed l ω x = a + b * tail K β x) (ht : 0 < t) :
    Real.exp (l * ω t) * deriv ω t = b * (-(S K t ^ (-β))) := by
  have hd := transformed_derivative l
    ((hc.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hh : transformed l ω =ᶠ[𝓝 t] fun x => a + b * tail K β x := by
    filter_upwards [lt_mem_nhds ht] with x hx
    exact he x hx
  exact hd.unique ((((tail_deriv hk hβ ht).const_mul b).const_add a).congr_of_eventuallyEq hh)

/-- In the subcritical exponent range, an intercept of the wrong sign
bounds the outer length by a multiple of the initial factor. -/
theorem positive_intercept (hk : 0 < K) (hβ : 0 < β) (hl : 0 < l) (hb : 0 < b)
    (hc : ContDiffOn ℝ 2 ω (Ioi 0))
    (hu : ∀ M : ℝ, ∃ s, 1 < s ∧ M < ∫ x in (1:ℝ)..s, Real.exp (ω x))
    (he : ∀ x > 0, transformed l ω x = a + b * tail K β x) : 0 < a := by
  by_contra! ha
  let P := lengthCoordinate (fun x => Real.exp (ω x))
  have h₀ : P 1 = 0 := by simp [P,lengthCoordinate]
  have hd (t : ℝ) (ht : 0 < t) : l*deriv ω t + β*K ≤ 0 := by
    have h₁ := he t ht
    rw [transformed,ite_eq_right hl.ne'] at h₁
    have h₂ := affine_deriv hk hβ hc he ht
    have h₃ : 0 < a + b * tail K β t := h₁ ▸ div_pos (Real.exp_pos _) hl
    have h₄ : l * (a+b*tail K β t) = Real.exp (l*ω t) := by
      rw [← h₁,mul_div_cancel₀ _ hl.ne']
    by_contra! hlt
    have hg := mul_pos hlt h₃
    have hx : l * deriv ω t * (a+b*tail K β t) = b * (-(S K t ^ (-β))) := by
      rw [mul_right_comm,h₄,h₂]
    have hy := mul_le_mul_of_nonneg_left (tail_bound hk hβ ht) hb.le
    linarith only [hg,hx,hy,mul_nonpos_of_nonneg_of_nonpos (mul_pos hβ hk).le ha]
  let F := fun x => -(l*Real.exp (ω x)+β*K*P x)
  have hm : MonotoneOn F (Ioi 0) := by
    refine increase (D := fun x => -(l*(Real.exp (ω x)*deriv ω x)+β*K*Real.exp (ω x)))
      (fun x hx => (((exp_deriv hc hx).const_mul l).add
        ((length_deriv hc hx).const_mul (β*K))).neg) ?_
    intro x hx
    linarith only [mul_nonpos_of_nonpos_of_nonneg (hd x hx) (Real.exp_pos (ω x)).le]
  obtain ⟨s,hs,hbig⟩ := hu (l*Real.exp (ω 1)/(β*K))
  have hb' : l*Real.exp (ω 1) < P s * (β*K) := (div_lt_iff₀ (mul_pos hβ hk)).mp hbig
  have hle := hm one_pos (zero_lt_one.trans hs) hs.le
  dsimp only [F] at hle
  rw [h₀] at hle
  linarith only [hb',hle,mul_pos hl (Real.exp_pos (ω s))]

/-- When p equals n, a slope less than one would give finite radial
length at zero, since S(t) is at least t. -/
theorem logarithmic_threshold (hk : 0 < K) (hb : 0 < b)
    (hc : ContDiffOn ℝ 2 ω (Ioi 0))
    (hlo : ∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x))
    (he : ∀ x > 0, transformed 0 ω x = a + b * tail K 1 x) : 1 ≤ b := by
  by_contra! hlt
  let P := lengthCoordinate (fun x => Real.exp (ω x))
  let F := fun x => x * Real.exp (ω x) - (1-b)*P x
  have hm : MonotoneOn F (Ioi 0) := by
    refine increase (D := fun x => 1*Real.exp (ω x)+x*(Real.exp (ω x)*deriv ω x)-
      (1-b)*Real.exp (ω x))
      (fun x hx => ((hasDerivAt_id' x).mul (exp_deriv hc hx)).sub
        ((length_deriv hc hx).const_mul (1-b))) ?_
    intro x hx
    have hder := affine_deriv hk one_pos hc he hx
    have hs := s_pos hk hx
    rw [zero_mul,Real.exp_zero,one_mul,Real.rpow_neg hs.le,Real.rpow_one] at hder
    have hh : 0 ≤ x * deriv ω x + b := by
      rw [hder,show x*(b * -(S K x)⁻¹)+b = b*(1-x/S K x) by ring]
      exact mul_nonneg hb.le (sub_nonneg.mpr ((div_le_one hs).mpr (Hyperbolic.area_ge hk hx.le)))
    linarith only [mul_nonneg (Real.exp_pos (ω x)).le hh]
  obtain ⟨s,hs,hs',hbig⟩ := hlo (Real.exp (ω 1)/(1-b))
  have h₀ : P 1 = 0 := by simp [P,lengthCoordinate]
  have h₁ : -P s = ∫ x in s..(1:ℝ), Real.exp (ω x) := by
    rw [show P s = ∫ x in (1:ℝ)..s, Real.exp (ω x) from rfl,← intervalIntegral.integral_symm]
  rw [← h₁,div_lt_iff₀ (sub_pos.mpr hlt)] at hbig
  have hh := hm hs one_pos hs'.le
  dsimp only [F] at hh
  rw [h₀] at hh
  linarith only [hh,hbig,mul_pos hs (Real.exp_pos (ω s))]

private theorem tail_edge_cont (hk : 0 < K) (hβ : 0 < β) (hβ' : β < 1) :
    ContinuousOn (tail K β) (Ici 0) := by
  have hi : IntegrableOn (fun x => S K x ^ (-β)) (Ioc 0 1) := by
    have hc : ContinuousOn (fun x => S K x ^ (-β)) (Ioc 0 1) :=
      (show ContinuousOn (S K) (Ioc 0 1) from
        fun x _ => (s_deriv hk x).continuousAt.continuousWithinAt).rpow_const
        (fun _ hx => Or.inl (s_pos hk hx.1).ne')
    have hb : IntegrableOn (fun x : ℝ => x ^ (-β)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -β)).1
    refine Integrable.mono' hb (hc.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (Real.norm_of_nonneg (Real.rpow_pos_of_pos (s_pos hk ht.1) (-β)).le).trans_le
      ((Real.rpow_le_rpow_iff_of_neg (s_pos hk ht.1) ht.1 (neg_neg_of_pos hβ)).mpr
        (Hyperbolic.area_ge hk ht.1.le))
  have ht := hi.union (tail_integrable hk hβ one_pos)
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at ht
  exact ht.continuousOn_Ici_primitive_Ioi

private theorem tail_pole_gt (hk : 0 < K) (hβ : 0 < β) (hβ' : β < 1) (ht : 0 < t) :
    tail K β t < tail K β 0 := by
  have hm : StrictAntiOn (tail K β) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (tail_edge_cont hk hβ hβ')
    rw [interior_Ici]
    intro x hx
    rw [(tail_deriv hk hβ hx).deriv]
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (s_pos hk hx) _)
  exact hm le_rfl ht.le ht

private theorem heights_unbounded (hc : ContDiffOn ℝ 2 ω (Ioi 0))
    (hlo : ∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x)) :
    ∀ M : ℝ, ∃ x > 0, M < ω x := by
  intro M
  by_contra! hbound
  obtain ⟨s,hs,hs',hbig⟩ := hlo (Real.exp M)
  have hcont : ContinuousOn (fun x => Real.exp (ω x)) (uIcc s 1) :=
    fun x hx => (hc.contDiffAt (Ioi_mem_nhds
      (show 0 < x from (lt_min hs one_pos).trans_le hx.1))).continuousAt.rexp.continuousWithinAt
  have ht := intervalIntegral.integral_mono_on (μ := volume) hs'.le
    hcont.intervalIntegrable (intervalIntegrable_const (c := Real.exp M))
    (fun t ht => Real.exp_le_exp.mpr (hbound t (hs.trans_le ht.1)))
  rw [intervalIntegral.integral_const,smul_eq_mul] at ht
  linarith only [ht,hbig,mul_pos hs (Real.exp_pos M)]

theorem vanishing_at_pole (hk : 0 < K) (hβ : 0 < β) (hβ' : β < 1) (hl : l < 0)
    (hb : 0 < b) (hc : ContDiffOn ℝ 2 ω (Ioi 0))
    (hlo : ∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x))
    (he : ∀ x > 0, transformed l ω x = a + b * tail K β x) :
    a + b * tail K β 0 = 0 := by
  have h₁ (x : ℝ) (hx : 0 < x) : Real.exp (l * ω x) = l * (a + b * tail K β x) := by
    rw [← he x hx,transformed,ite_eq_right hl.ne,mul_div_cancel₀ _ hl.ne]
  have ht : Tendsto (fun x => l * (a+b*tail K β x)) (𝓝[>] 0) (𝓝 (l*(a+b*tail K β 0))) :=
    (tendsto_const_nhds.add (((tail_edge_cont hk hβ hβ' 0 le_rfl).mono
      Ioi_subset_Ici_self).tendsto.const_mul b)).const_mul l
  have hn : 0 ≤ l*(a+b*tail K β 0) := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← h₁ x hx]
    exact (Real.exp_pos _).le
  have hz : l * (a + b * tail K β 0) = 0 := by
    by_contra h
    have hp := hn.lt_of_ne (Ne.symm h)
    obtain ⟨x,hx,hx'⟩ := heights_unbounded hc hlo (Real.log (l * (a + b * tail K β 0))/l)
    have hh := Real.exp_lt_exp.mpr ((div_lt_iff_of_neg hl).mp hx')
    rw [Real.exp_log hp,mul_comm (ω x),h₁ x hx] at hh
    exact hh.not_ge (mul_le_mul_of_nonpos_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (tail_pole_gt hk hβ hβ' hx).le hb.le)) hl.le)
  exact (mul_eq_zero.mp hz).resolve_left hl.ne

end PLaplace.Conformal
end

noncomputable section
namespace PLaplace.Conformal
open MeasureTheory Set Filter Topology Flux Green
variable {K β a b l t : ℝ} {ω : ℝ → ℝ}

private theorem exp_power (w : ℝ) (hl : l ≠ 0) (ha : 0 < a) :
    Real.exp w = a ^ l⁻¹ ↔ Real.exp (l*w) = a := by
  rw [← Real.rpow_left_inj (Real.exp_pos w).le (Real.rpow_pos_of_pos ha _).le hl,
    Real.rpow_inv_rpow ha.le hl,Real.rpow_def_of_pos (Real.exp_pos w),Real.log_exp,mul_comm w]

private theorem exp_scaled (w : ℝ) (hl : l ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    Real.exp w = a * b ^ l⁻¹ ↔ Real.exp (l*w) = a ^ l * b := by
  rw [← Real.rpow_left_inj (Real.exp_pos w).le (mul_pos ha (Real.rpow_pos_of_pos hb _)).le hl,
    Real.mul_rpow ha.le (Real.rpow_pos_of_pos hb _).le,Real.rpow_inv_rpow hb.le hl,
    Real.rpow_def_of_pos (Real.exp_pos w),Real.log_exp,mul_comm w]

private def forms (K β l : ℝ) (ω : ℝ → ℝ) : Prop :=
  (0 < l → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ t > 0, Real.exp (ω t) = (A+B*tail K β t) ^ l⁻¹) ∧
  (l = 0 → ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧
    ∀ t > 0, Real.exp (ω t) = A * Real.exp (B*tail K β t)) ∧
  (l < 0 → ∃ A : ℝ, 0 < A ∧
    ∀ t > 0, Real.exp (ω t) = A * (1-tail K β t/tail K β 0) ^ l⁻¹)

private theorem tail_ratio (hk : 0 < K) (hβ : 0 < β) (hβ' : β < 1) (ht : 0 < t) :
    0 < tail K β 0 ∧ 0 < 1 - tail K β t / tail K β 0 := by
  have h₁ := tail_pole_gt hk hβ hβ' ht
  have h₀ := (tail_pos hk hβ ht).trans h₁
  exact ⟨h₀,sub_pos.mpr ((div_lt_one h₀).mpr h₁)⟩

private theorem affine_iff_forms (hk : 0 < K) (hβ : 0 < β) (hl : 2*l = β-1)
    (hc : ContDiffOn ℝ 2 ω (Ioi 0))
    (hlo : ∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x))
    (hu : ∀ M : ℝ, ∃ s, 1 < s ∧ M < ∫ x in (1:ℝ)..s, Real.exp (ω x)) :
    (∃ a b : ℝ, 0 < b ∧ ∀ x > 0, transformed l ω x = a + b * tail K β x) ↔
      forms K β l ω := by
  constructor
  · rintro ⟨a,b,hb,he⟩
    refine ⟨?_,?_,?_⟩
    · intro hp
      have ha := positive_intercept hk hβ hp hb hc hu he
      refine ⟨l*a,l*b,mul_pos hp ha,mul_pos hp hb,?_⟩
      intro t ht
      have h₁ := he t ht
      rw [transformed,ite_eq_right hp.ne',div_eq_iff hp.ne'] at h₁
      rw [exp_power _ hp.ne' (add_pos (mul_pos hp ha)
        (mul_pos (mul_pos hp hb) (tail_pos hk hβ ht))),h₁]
      ring
    · intro hz
      subst l
      have hβ' : β = 1 := by linarith
      subst β
      refine ⟨Real.exp a,b,Real.exp_pos _,logarithmic_threshold hk hb hc hlo he,?_⟩
      intro t ht
      have h₁ := he t ht
      rw [transformed,ite_eq_left rfl] at h₁
      rw [h₁,Real.exp_add]
    · intro hn
      have hβ' : β < 1 := by linarith
      have hz := vanishing_at_pole hk hβ hβ' hn hb hc hlo he
      have h₀ := (tail_ratio hk hβ hβ' one_pos).1
      have ha : a < 0 := by linarith only [hz,mul_pos hb h₀]
      have hp := mul_pos_of_neg_of_neg hn ha
      refine ⟨(l*a)^l⁻¹,Real.rpow_pos_of_pos hp _,?_⟩
      intro t ht
      have h₁ := he t ht
      rw [transformed,ite_eq_right hn.ne,div_eq_iff hn.ne] at h₁
      rw [exp_scaled _ hn.ne (Real.rpow_pos_of_pos hp _) (tail_ratio hk hβ hβ' ht).2,
        Real.rpow_inv_rpow hp.le hn.ne,h₁,show a = -b*tail K β 0 by linarith only [hz]]
      field_simp
      ring
  · rintro ⟨hpos,hzero,hneg⟩
    rcases lt_trichotomy 0 l with h|h|h
    · obtain ⟨A,B,hA,hB,hf⟩ := hpos h
      refine ⟨A/l,B/l,div_pos hB h,?_⟩
      intro t ht
      have h₁ := (exp_power _ h.ne' (add_pos hA (mul_pos hB (tail_pos hk hβ ht)))).mp (hf t ht)
      rw [transformed,ite_eq_right h.ne',h₁]
      ring
    · obtain ⟨A,B,hA,hB,hf⟩ := hzero h.symm
      refine ⟨Real.log A,B,zero_lt_one.trans_le hB,?_⟩
      intro t ht
      rw [transformed,ite_eq_left h.symm,← Real.exp_eq_exp,hf t ht,Real.exp_add,Real.exp_log hA]
    · obtain ⟨A,hA,hf⟩ := hneg h
      have hβ' : β < 1 := by linarith
      have h₀ := (tail_ratio hk hβ hβ' one_pos).1
      refine ⟨A^l/l,-(A^l)/(l*tail K β 0),
        div_pos_of_neg_of_neg (neg_neg_of_pos (Real.rpow_pos_of_pos hA _))
          (mul_neg_of_neg_of_pos h h₀),?_⟩
      intro t ht
      have h₁ := (exp_scaled _ h.ne hA (tail_ratio hk hβ hβ' ht).2).mp (hf t ht)
      rw [transformed,ite_eq_right h.ne,h₁]
      ring

/-- The full three-way classification on the complete model ray.
The zero-curvature-change equation is equivalent to the displayed
factor, under the two length conditions in Theorem 1.6. In the last
case the value at zero is the actual integral starting at the pole. -/
theorem complete_model_factors {m : ℕ} {p : ℝ} (hm : 0 < m) (hp : 1 < p)
    (hk : 0 < K) (hc : ContDiffOn ℝ 2 ω (Ioi 0))
    (hlo : ∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x))
    (hu : ∀ M : ℝ, ∃ s, 1 < s ∧ M < ∫ x in (1:ℝ)..s, Real.exp (ω x)) :
    let n := (m:ℝ)+1
    let G := tail K ((m:ℝ)/(p-1))
    (∀ t > 0, Warped.criterion m p K ω t = 0) ↔
      (p < n → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
        ∀ t > 0, Real.exp (ω t) = (A+B*G t) ^ (2*(p-1)/(n-p))) ∧
      (p = n → ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧
        ∀ t > 0, Real.exp (ω t) = A * Real.exp (B*G t)) ∧
      (n < p → ∃ A : ℝ, 0 < A ∧
        ∀ t > 0, Real.exp (ω t) = A * (1-G t/G 0) ^ (2*(p-1)/(n-p))) := by
  intro n G
  let β := (m:ℝ)/(p-1)
  let l := (n-p)/(2*(p-1))
  have hd := sub_pos.mpr hp
  have hden := mul_pos two_pos hd
  have hβ : 0 < β := div_pos (by exact_mod_cast hm) hd
  have hl : 2*l = β-1 := by unfold l n β; field_simp; ring
  obtain ⟨F,hF,he⟩ := normalized_zero_iff_affine hm hp hk hc hlo
  have hG (x : ℝ) (hx : 0 < x) : F x = tail K β x := by
    have h := hF x hx
    simp only [neg_div] at h
    exact tendsto_nhds_unique h
      (intervalIntegral_tendsto_integral_Ioi x (tail_integrable hk hβ hx) tendsto_id)
  have h₁ : (∀ t > 0, Warped.criterion m p K ω t = 0) ↔
      ∃ a b : ℝ, 0 < b ∧ ∀ x > 0, transformed l ω x = a + b * tail K β x := by
    simp only [Warped.criterion,show (m:ℝ)+1-1 = (m:ℝ) by ring]
    rw [he]
    constructor
    · rintro ⟨a,b,hb,hab⟩
      exact ⟨a,b,hb,fun x hx => (hab x hx).trans (by rw [hG x hx])⟩
    · rintro ⟨a,b,hb,hab⟩
      exact ⟨a,b,hb,fun x hx => (hab x hx).trans (by rw [hG x hx])⟩
  have hpos : 0 < l ↔ p < n := by
    unfold l
    rw [lt_div_iff₀ hden,zero_mul,sub_pos]
  have hneg : l < 0 ↔ n < p := by
    unfold l
    rw [div_lt_iff₀ hden,zero_mul,sub_neg]
  have hz : l = 0 ↔ p = n := by
    unfold l
    rw [div_eq_iff hden.ne',zero_mul,sub_eq_zero,eq_comm]
  rw [h₁,affine_iff_forms hk hβ hl hc hlo hu,forms,hpos,hneg,hz,
    show l⁻¹ = 2*(p-1)/(n-p) by rw [show l = (n-p)/(2*(p-1)) from rfl,inv_div]]

/-- Direct geometric form. Equality for the transformed normal
Schouten curvature at every positive radius of the model is expressed
by the three explicit Green factors, with the normalization at infinity. -/
theorem model_equality_factors {m : ℕ} {p : ℝ} {V Z f : ℝ → ℝ}
    (hn : 2 < (m:ℝ)+1) (g : Radial m p (S K) f V Z)
    (hk : 0 < K) (hc : ContDiffOn ℝ 2 ω (Ioi 0))
    (hlo : ∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x))
    (hu : ∀ M : ℝ, ∃ s, 1 < s ∧ M < ∫ x in (1:ℝ)..s, Real.exp (ω x)) :
    let n := (m:ℝ)+1
    let G := tail K ((m:ℝ)/(p-1))
    (∀ t > 0, Warped.defect m p K V V ω t t = 0) ↔
      (p < n → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
        ∀ t > 0, Real.exp (ω t) = (A+B*G t) ^ (2*(p-1)/(n-p))) ∧
      (p = n → ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧
        ∀ t > 0, Real.exp (ω t) = A * Real.exp (B*G t)) ∧
      (n < p → ∃ A : ℝ, 0 < A ∧
        ∀ t > 0, Real.exp (ω t) = A * (1-G t/G 0) ^ (2*(p-1)/(n-p))) := by
  refine Iff.trans ?_ (complete_model_factors g.hm g.hp hk hc hlo hu)
  constructor
  · intro he t ht
    have h := he t ht
    rw [Warped.model_criterion hn g hk ht (hc.contDiffAt (Ioi_mem_nhds ht)),neg_eq_zero] at h
    exact h
  intro he t ht
  rw [Warped.model_criterion hn g hk ht (hc.contDiffAt (Ioi_mem_nhds ht)),he t ht,neg_zero]

end PLaplace.Conformal
end
