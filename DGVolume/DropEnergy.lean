module

public import DropPower

/-! # A lower mass bound independent of the dual source -/

@[expose] public section

noncomputable section
namespace PLaplace.Dirichlet.Drop
open Set Filter Topology MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {η β χ C δ : ℝ} {P G : X → ℝ}

/-- The gain in integrability is used only above a fixed level. -/
theorem power_energy (hχ : 1 < χ) (hC : 0 < C) (hη : 0 < η) (hη' : η < 1)
    (hβ : β = (1-η)/2) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hP : 0 ≤ᵐ[μ] P) (hi : Integrable P μ) (hm : ∫ x, P x ∂μ ≤ 1)
    (hE : Integrable (fun x => weight η δ (P x) * G x ^ 2) μ)
    (he : ∫ x, weight η δ (P x) * G x ^ 2 ∂μ ≤ δ^(-η)/η)
    (hs : (∫ x, z β δ (P x) ^ (2*χ) ∂μ) ^ χ⁻¹ ≤ C *
       ∫ x, z β δ (P x) ^ 2 + β^2 * (weight η δ (P x) * G x ^ 2) ∂μ) :
    ∫ x, z β δ (P x) ^ (2*χ) ∂μ ≤ (C * (3 + β^2 * (δ^(-η)/η))) ^ χ := by
  have hβ' : 0 < β := by linarith
  have hx : 0 < χ := zero_lt_one.trans hχ
  have hq : 0 ≤ ∫ x, z β δ (P x) ^ (2*χ) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hP] with x ht
    exact Real.rpow_nonneg (z_nonneg hδ.1 hβ' ht) _
  have hJ : (∫ x, z β δ (P x) ^ 2 + β^2 * (weight η δ (P x) * G x ^ 2) ∂μ) ≤
       3 + β^2 * (δ^(-η)/η) := by
    let U := fun x => z β δ (P x)^2 + β^2 * (weight η δ (P x) * G x ^ 2)
    by_cases h : Integrable U μ
    · have hF := hE.const_mul (β^2)
      have hZ := (integrable_const (1:ℝ) (μ := μ)).add (hi.add (integrable_const δ))
      have hle := integral_mono_ae h (hZ.add hF) (by
        filter_upwards [hP] with x hx
        exact add_le_add (z_square hx hδ.1 hβ' (by linarith)) le_rfl)
      rw [integral_add' hZ hF, integral_add' (integrable_const (1:ℝ))
        (hi.add (integrable_const δ)), integral_add' hi (integrable_const δ),
        integral_const_mul,integral_const,integral_const,probReal_univ,one_smul,one_smul] at hle
      exact hle.trans (add_le_add (by linarith only [hm,hδ.2])
        (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
    rw [show (fun x => z β δ (P x) ^ 2 + β^2 * (weight η δ (P x) * G x ^ 2)) = U from rfl,
      integral_undef h]
    have hdp := hδ.1
    positivity
  rw [← Real.rpow_inv_rpow hq hx.ne'] 
  exact Real.rpow_le_rpow (Real.rpow_nonneg hq _)
    (hs.trans (mul_le_mul_of_nonneg_left hJ hC.le)) hx.le

/-- G is the square root of the scaled energy density of P. The last
two hypotheses are the tests in the dual equation and the Sobolev
inequality evaluated on a concave power, respectively. -/
def PowerBounds (μ : Measure X) (χ C : ℝ) (P G : X → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∀ δ ∈ Ioc (0:ℝ) 1,
    let β := (1-η)/2
    Integrable (fun x => weight η δ (P x) * G x ^ 2) μ ∧
    (∫ x, weight η δ (P x) * G x ^ 2 ∂μ) ≤ δ^(-η)/η ∧
    Integrable (fun x => z β δ (P x) ^ (2*χ)) μ ∧
    (∫ x, z β δ (P x) ^ (2*χ) ∂μ) ^ χ⁻¹ ≤ C *
       ∫ x, z β δ (P x) ^ 2 + β^2 * (weight η δ (P x) * G x ^ 2) ∂μ

/-- The mass of a dual solution cannot be small, uniformly in its
forcing, the domain, the radius and the measure. -/
theorem mass_bound (hχ : 1 < χ) (hC : 0 < C) (B : ℝ) :
    ∃ θ ∈ Ioc (0:ℝ) 1, ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X)
      [IsProbabilityMeasure μ] (P G : X → ℝ), Integrable P μ → Integrable G μ →
      0 ≤ᵐ[μ] P → PowerBounds μ χ C P G →
      1 ≤ (∫ x, P x ∂μ) + B * (∫ x, G x ∂μ) → θ ≤ ∫ x, P x ∂μ := by
  obtain ⟨η,hη,hη',hg⟩ := choose_power hχ
  let β := (1-η)/2
  have hβ : 0 < β := half_pos (sub_pos.mpr hη')
  obtain ⟨δ,hδ,hshift⟩ := choose_shift B hη hη'
  let M := (C*(3+β^2*(δ^(-η)/η)))^χ
  have hM : 0 < M := by have hd := hδ.1; unfold M; positivity
  let ε := 1/4/M
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨A,hA,hpt⟩ := pointwise B (zero_lt_one.trans hχ) hβ hδ.1 hε hη hη' hg
  have ha : 0 < 1+A := by linarith
  have hsmall : 1/2/(1+A) ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
  refine ⟨1/2/(1+A),⟨by positivity,hsmall⟩,?_⟩
  intro X _ μ _ P G hP hG hnn hbound hone
  rcases le_total 1 (∫ x, P x ∂μ) with hm|hm
  · exact hsmall.trans hm
  obtain ⟨hE,he,hZ,hz⟩ := hbound η hη hη' δ hδ
  have htop := power_energy hχ hC hη hη' rfl hδ hnn hP hm hE he hz
  have h1 := hE.const_mul δ
  have h2 := hP.const_mul A
  have h3 := hZ.const_mul ε
  have h4 := integrable_const (4*B^2*δ^η) (μ := μ)
  have hle := integral_mono_ae (hG.const_mul B) (((h1.add h2).add h3).add h4) (by
    filter_upwards [hnn] with x hx
    exact hpt _ hx _)
  rw [integral_add' ((h1.add h2).add h3) h4, integral_add' (h1.add h2) h3,
    integral_add' h1 h2] at hle
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul] at hle
  have hem : ε * M = 1/4 := div_mul_cancel₀ _ hM.ne'
  apply (div_le_iff₀ ha).mpr
  unfold M β at hem
  linarith only [mul_le_mul_of_nonneg_left he hδ.1.le, mul_le_mul_of_nonneg_left htop hε.le,
    hshift,hem,hle,hone]

end PLaplace.Dirichlet.Drop
end
