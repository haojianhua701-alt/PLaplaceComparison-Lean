module

public import PLaplaceApplications
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # From the regular-point derivative to uniform bounds for finite increments -/

@[expose] public section
noncomputable section
namespace PLaplace.Regular
open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The minimum on the dual unit sphere controls all covectors. -/
theorem coercive [FiniteDimensional ℝ E]
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (D : (E × (E →L[ℝ] ℝ)) →L[ℝ] E)
    (h : ∀ ζ : E →L[ℝ] ℝ, ζ ≠ 0 → 0 < ζ (D (0, ζ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ : E →L[ℝ] ℝ, c * ‖ζ‖ ^ 2 ≤ ζ (D (0, ζ)) := by
  let S := sphere (0 : E →L[ℝ] ℝ) 1
  let Q := fun ζ : E →L[ℝ] ℝ => ζ (D (0, ζ))
  have unit (ζ : E →L[ℝ] ℝ) (hz : ζ ≠ 0) : ‖ζ‖⁻¹ • ζ ∈ S := by
    rw [show S = sphere (0 : E →L[ℝ] ℝ) 1 from rfl,mem_sphere_zero_iff_norm,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hc : Continuous Q := continuous_id.clm_apply
    (D.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨η,hη,hmin⟩ := (isCompact_sphere (0 : E →L[ℝ] ℝ) 1).exists_isMinOn
    ⟨_,unit ξ hξ⟩ hc.continuousOn
  have hη' : η ≠ 0 := by
    intro he
    simp [he] at hη
  refine ⟨Q η,h η hη',?_⟩
  intro ζ
  by_cases hz : ζ = 0
  · simp [hz]
  have hv : Q η ≤ Q (‖ζ‖⁻¹ • ζ) := hmin (unit ζ hz)
  have hp : 0 < ‖ζ‖ := norm_pos_iff.mpr hz
  have eq : (0,‖ζ‖⁻¹ • ζ) = ‖ζ‖⁻¹ • ((0:E),ζ) := by
    ext <;> simp
  unfold Q at hv ⊢
  rw [eq,map_smul,smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at hv
  field_simp at hv
  linarith only [hv]

/-- A regular derivative gives a two-point estimate. In the first
inequality the base point is fixed and the covector varies. The second
allows the base point and the covector to vary together. -/
theorem elliptic_patch [FiniteDimensional ℝ E]
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ≠ 0) {x : E}
    {F : (E × (E →L[ℝ] ℝ)) → E}
    {D : (E × (E →L[ℝ] ℝ)) →L[ℝ] E}
    (hd : HasStrictFDerivAt F D (x, ξ))
    (hp : ∀ ζ : E →L[ℝ] ℝ, ζ ≠ 0 → 0 < ζ (D (0, ζ))) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ∃ U ∈ 𝓝 (x, ξ),
      (∀ y : E, ∀ η ζ : E →L[ℝ] ℝ, (y,η) ∈ U → (y,ζ) ∈ U →
        c * ‖η - ζ‖ ^ 2 ≤ (η - ζ) (F (y,η) - F (y,ζ))) ∧
      (∀ a ∈ U, ∀ b ∈ U, ‖F a - F b‖ ≤ L * ‖a - b‖) := by
  obtain ⟨c,hc,hco⟩ := coercive hξ D hp
  obtain ⟨U,hU,hx,herr⟩ := exists_nhds_square (hd.isLittleO.def (half_pos hc))
  obtain ⟨L,V,hV,hL⟩ := hd.exists_lipschitzOnWith
  refine ⟨c/2,(L:ℝ)+1,half_pos hc,by positivity,U ∩ V,inter_mem (hU.mem_nhds hx) hV,?_,?_⟩
  · intro y η ζ hη hζ
    let d := η - ζ
    let w := F (y,η) - F (y,ζ)
    have he : ‖w - D (0,d)‖ ≤ c/2 * ‖d‖ := by
      have e := herr (mk_mem_prod hη.1 hζ.1)
      have hsub : (y,η) - (y,ζ) = ((0:E),d) := by simp [d,Prod.mk_sub_mk]
      have hh : ‖((0:E),d)‖ = ‖d‖ := by simp [Prod.norm_def]
      change ‖w - D ((y,η) - (y,ζ))‖ ≤ c/2 * ‖(y,η) - (y,ζ)‖ at e
      rwa [hsub,hh] at e
    have hg := (d.le_opNorm (w - D (0,d))).trans (mul_le_mul_of_nonneg_left he (norm_nonneg d))
    rw [Real.norm_eq_abs,map_sub] at hg
    change c/2 * ‖d‖ ^ 2 ≤ d w
    nlinarith only [(abs_le.mp hg).1,hco d]
  intro a ha b hb
  exact (lipschitzOnWith_iff_norm_sub_le.mp hL ha.2 hb.2).trans
    (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _))

end PLaplace.Regular
end
/-! # Strict ellipticity of the weighted metric flux -/

noncomputable section
namespace PLaplace.Regular
open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {x : E} {ρ : E → ℝ} {A : E → (E →L[ℝ] ℝ) →L[ℝ] E}
  {ξ : E →L[ℝ] ℝ} {p : ℝ}

def flux (p : ℝ) (ρ : E → ℝ) (A : E → (E →L[ℝ] ℝ) →L[ℝ] E)
    (z : E × (E →L[ℝ] ℝ)) :=
  (ρ z.1 * (z.2 (A z.1 z.2))^(p/2-1)) • A z.1 z.2

theorem flux_smooth (hρ : ContDiffAt ℝ 1 ρ x) (hA : ContDiffAt ℝ 1 A x)
    (hpos : 0 < ξ (A x ξ)) (p : ℝ) :
    ContDiffAt ℝ 1 (flux p ρ A) (x,ξ) := by
  have hz : ContDiffAt ℝ 1 (fun z : E × (E →L[ℝ] ℝ) => A z.1 z.2) (x,ξ) :=
    (hA.comp (x,ξ) contDiffAt_fst).clm_apply contDiffAt_snd
  have hq : ContDiffAt ℝ 1 (fun z : E × (E →L[ℝ] ℝ) => z.2 (A z.1 z.2)) (x,ξ) :=
    contDiffAt_snd.clm_apply hz
  exact ((hρ.comp (x,ξ) contDiffAt_fst).mul (hq.rpow_const_of_ne hpos.ne')).smul hz

private theorem elliptic_scalar {w y z : ℝ}
    (hp : 1 < p) (hw : 0 < w) (hy : 0 < y) (h : z^2 ≤ w*y) :
    0 < y + (p-2) * z^2 / w := by
  apply (mul_pos_iff_of_pos_right hw).mp
  rw [add_mul,div_mul_cancel₀ _ hw.ne']
  rcases le_total 2 p with he|he
  · exact add_pos_of_pos_of_nonneg (mul_pos hy hw)
      (mul_nonneg (sub_nonneg.mpr he) (sq_nonneg _))
  nlinarith only [mul_le_mul_of_nonpos_left h (sub_nonpos.mpr he),
    mul_pos (sub_pos.mpr hp) (mul_pos hw hy)]

/-- Evaluate the full derivative on a purely vertical increment through
a one-dimensional affine perturbation. -/
theorem flux_deriv_positive (hp : 1 < p) (hρ : 0 < ρ x) (hw : 0 < ξ (A x ξ))
    (hsym : ∀ η ζ : E →L[ℝ] ℝ, η (A x ζ) = ζ (A x η))
    (hpos : ∀ η : E →L[ℝ] ℝ, η ≠ 0 → 0 < η (A x η))
    (hcs : ∀ ζ : E →L[ℝ] ℝ, (ζ (A x ξ))^2 ≤ ξ (A x ξ) * ζ (A x ζ))
    {D : (E × (E →L[ℝ] ℝ)) →L[ℝ] E}
    (hd : HasFDerivAt (flux p ρ A) D (x,ξ)) :
    ∀ ζ : E →L[ℝ] ℝ, ζ ≠ 0 → 0 < ζ (D (0,ζ)) := by
  intro ζ hζ
  let θ := fun t : ℝ => ξ + t • ζ
  have hz : θ 0 = ξ := by simp [θ]
  have hθ : HasDerivAt θ ζ 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const ζ).const_add ξ
  have hr : HasDerivAt (fun t => A x (θ t)) (A x ζ) 0 :=
    (A x).hasFDerivAt.comp_hasDerivAt _ hθ
  have hq := hθ.clm_apply hr
  rw [hz,hsym ξ ζ] at hq
  have hpow := hq.rpow_const (p := p/2-1)
    (Or.inl (show θ 0 (A x (θ 0)) ≠ 0 by rw [hz]; exact hw.ne'))
  have htest := (ζ.hasFDerivAt.comp_hasDerivAt (0:ℝ) hr)
  have he := (hpow.const_mul (ρ x)).mul htest
  have hpath : HasDerivAt (fun t => (x, θ t)) (0, ζ) 0 :=
    HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) x) hθ
  have hd' : HasDerivAt (fun t => flux p ρ A (x, θ t)) (D (0,ζ)) 0 := by
    have hf : HasFDerivAt (flux p ρ A) D ((fun t => (x,θ t)) 0) := by
      dsimp only
      rwa [hz]
    exact hf.comp_hasDerivAt _ hpath
  have hv := ζ.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd'
  have hformula : ζ (D (0,ζ)) = ρ x * (ξ (A x ξ))^(p/2-1) *
      (ζ (A x ζ) + (p-2)*(ζ (A x ξ))^2 / ξ (A x ξ)) := by
    have he' : HasDerivAt (fun t => ζ (flux p ρ A (x,θ t)))
        (ρ x * (ξ (A x ξ))^(p/2-1) *
        (ζ (A x ζ) + (p-2)*(ζ (A x ξ))^2 / ξ (A x ξ))) 0 := by
      simp only [flux,map_smul,smul_eq_mul]
      refine he.congr_deriv ?_
      simp only [Function.comp_apply,hz,Real.rpow_sub_one hw.ne' (p/2-1)]
      ring
    exact hv.unique he'
  rw [hformula]
  exact mul_pos (mul_pos hρ (Real.rpow_pos_of_pos hw _))
    (elliptic_scalar hp hw (hpos ζ hζ) (hcs ζ))

end PLaplace.Regular
end
