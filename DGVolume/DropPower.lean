module

public import PLaplaceApplications

/-!
# A power test for the dual equation

Use a fixed positive shift and split the height into three ranges.
A single Sobolev estimate on a concave power suffices. The small shift
and the cutoff between the two upper ranges are independent of the
right hand side of the dual problem.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Dirichlet.Drop
open Set Filter Topology MeasureTheory

variable {B η β χ δ ε : ℝ}

def z (β δ t : ℝ) := (t+δ)^β - δ^β
def weight (η δ t : ℝ) := (t+δ)^(-(1+η))

theorem choose_power (hχ : 1 < χ) :
    ∃ η > 0, η < 1 ∧ 1+η < (1-η)/2*(2*χ) := by
  let η := (χ-1)/(2*(χ+1))
  have hp : 0 < χ+1 := by linarith
  have he : η * (2*(χ+1)) = χ-1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨η,div_pos (by linarith) (by positivity),?_,?_⟩
  · apply (div_lt_iff₀ (by positivity : 0 < 2*(χ+1))).mpr
    linarith
  nlinarith only [he,hχ]

theorem choose_shift (B : ℝ) (hη : 0 < η) (h : η < 1) :
    ∃ δ ∈ Ioc (0:ℝ) 1, δ * (δ^(-η)/η) + 4*B^2 * δ^η ≤ 1/4 := by
  have ht (u : ℝ) (hu : 0 < u) :
      Tendsto (fun t : ℝ => t^u) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => t^u) 0 :=
      continuousAt_id.rpow_const (Or.inr hu.le)
    simpa only [Real.zero_rpow hu.ne'] using hc.continuousWithinAt (s := Ioi 0)
      |>.tendsto
  have hlim := ((ht _ (sub_pos.mpr h)).div_const η).add ((ht _ hη).const_mul (4*B^2))
  rw [zero_div,mul_zero,add_zero] at hlim
  have hδ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx hx'
    exact ⟨hx,hx'⟩
  obtain ⟨δ,⟨hp,hl⟩,hs⟩ := (hδ.and
    (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))).exists
  refine ⟨δ,⟨hp,hl.le⟩,?_⟩
  change δ^(1-η)/η + 4*B^2 * δ^η < 1/4 at hs
  rw [sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one,mul_div_assoc] at hs
  exact hs.le

theorem z_nonneg (hδ : 0 < δ) (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ z β δ t :=
  sub_nonneg.mpr (Real.rpow_le_rpow hδ.le (le_add_of_nonneg_left ht) hβ.le)

theorem z_square {t : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (hβ : 0 < β) (hβ' : β*2 ≤ 1) :
    z β δ t ^ 2 ≤ 1+(t+δ) := by
  have hp := add_pos_of_nonneg_of_pos ht hδ
  apply le_trans (pow_le_pow_left₀ (z_nonneg hδ hβ ht)
    (sub_le_self _ (Real.rpow_nonneg hδ.le β)) 2)
  rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,Nat.cast_ofNat]
  rcases le_total (t+δ) 1 with h|h
  · exact (Real.rpow_le_one hp.le h (by positivity)).trans (le_add_of_nonneg_right hp.le)
  exact (Real.rpow_le_rpow_of_exponent_le h hβ').trans
    (by rw [Real.rpow_one]; exact le_add_of_nonneg_left zero_le_one)

private theorem high (B : ℝ) (hχ : 0 < χ) (hβ : 0 < β) (hδ : 0 < δ)
    (hε : 0 < ε) (hg : 1+η < β*(2*χ)) :
    ∃ T ≥ (1:ℝ), ∀ t : ℝ, 0 ≤ t → T ≤ t+δ →
      B^2/δ * (t+δ)^(1+η) ≤ ε * z β δ t ^ (2*χ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 <|
    ((eventually_ge_atTop (1:ℝ)).and
      (((tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop (2*δ^β))).and
        ((tendsto_rpow_atTop (sub_pos.mpr hg)).eventually
          (eventually_ge_atTop (B^2/δ * 2^(2*χ) / ε)))))
  refine ⟨max T 1,le_max_right _ _,?_⟩
  intro t ht h
  obtain ⟨_,hh,hg'⟩ := hT _ ((le_max_left _ _).trans h)
  have hp := add_pos_of_nonneg_of_pos ht hδ
  have hlow : (t+δ)^β ≤ 2*z β δ t := by unfold z; linarith only [hh]
  have hi := Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) hlow
    (mul_pos (by norm_num : (0:ℝ)<2) hχ).le
  rw [← Real.rpow_mul hp.le,Real.mul_rpow (by norm_num) (z_nonneg hδ hβ ht)] at hi
  rw [div_le_iff₀ hε] at hg'
  have hq := mul_le_mul_of_nonneg_right hg' (Real.rpow_nonneg hp.le (1+η))
  rw [mul_right_comm _ ε,← Real.rpow_add hp,sub_add_cancel] at hq
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*χ))
  linarith only [hq,mul_le_mul_of_nonneg_left hi hε.le]

theorem pointwise (B : ℝ) (hχ : 0 < χ) (hβ : 0 < β) (hδ : 0 < δ)
    (hε : 0 < ε) (hη : 0 < η) (hη' : η < 1) (hg : 1+η < β*(2*χ)) :
    ∃ A ≥ (0:ℝ), ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ,
      B*u ≤ δ*(weight η δ t * u^2) + A*t + ε*z β δ t^(2*χ) + 4*B^2*δ^η := by
  obtain ⟨T,hT,hbig⟩ := high B hχ hβ hδ hε hg
  have hTp := zero_lt_one.trans_le hT
  refine ⟨B^2/δ*(2*T^η),by positivity,?_⟩
  intro t ht u
  have hp := add_pos_of_nonneg_of_pos ht hδ
  have hq : 0 < weight η δ t := Real.rpow_pos_of_pos hp _
  have hw : B*u ≤ δ*(weight η δ t*u^2) + B^2/δ * (t+δ)^(1+η) := by
    have h1 : weight η δ t * (t+δ)^(1+η) = 1 := by
      unfold weight
      rw [← Real.rpow_add hp,neg_add_cancel,Real.rpow_zero]
    apply le_of_mul_le_mul_left _ (mul_pos hδ hq)
    rw [mul_add]
    have he : δ * weight η δ t * (B^2/δ * (t+δ)^(1+η)) = B^2 := by
      calc
        _ = (B^2/δ * δ) * (weight η δ t * (t+δ)^(1+η)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hδ.ne',h1,mul_one]
    rw [he]
    nlinarith only [sq_nonneg (δ * weight η δ t * u - B),sq_nonneg B,
      sq_nonneg (δ * weight η δ t * u)]
  have hA : 0 ≤ B^2/δ * (2*T^η)*t := by positivity
  have hE := mul_nonneg hε.le (Real.rpow_nonneg (z_nonneg hδ hβ ht) (2*χ))
  have hB : 0 ≤ 4*B^2*δ^η := by positivity
  by_cases h : T ≤ t+δ
  · linarith only [hw,hbig t ht h,hA,hB]
  rcases le_total δ t with hx|hx
  · have hi : (t+δ)^(1+η) ≤ 2*t*T^η := by
      rw [Real.rpow_add hp,Real.rpow_one]
      exact mul_le_mul (by linarith) (Real.rpow_le_rpow hp.le (le_of_not_ge h) hη.le)
        (by positivity) (by positivity)
    linarith only [hw,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ B^2/δ),hE,hB]
  have hi : (t+δ)^(1+η) ≤ 4*δ*δ^η := by
    have h2 : (2:ℝ)^η ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ)≤2) hη'.le
    calc
      _ ≤ (2*δ)^(1+η) := Real.rpow_le_rpow hp.le (by linarith) (by positivity)
      _ = 2*δ*(2^η*δ^η) := by
        rw [Real.rpow_add (by positivity),Real.rpow_one,
          Real.mul_rpow (by norm_num) hδ.le]
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2*δ*δ^η)]
  have hf : B^2/δ * (4*δ*δ^η) = 4*B^2*δ^η := by field_simp
  linarith only [hw,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ B^2/δ),hE,hA,hf]

end PLaplace.Dirichlet.Drop
end
