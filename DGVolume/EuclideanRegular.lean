module

public import PLaplaceCombined
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! # The Euclidean radial test at its center -/

noncomputable section
namespace PLaplace.InitialBranch

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : ℕ} {p R : ℝ} {f U Y : ℝ → ℝ}

/-- The field is zero at the origin. -/
def field (Y : ℝ → ℝ) (x : E) := (-Y ‖x‖) • (‖x‖⁻¹ • x)

theorem field_zero (Y : ℝ → ℝ) : field Y (0 : E) = 0 := by simp [field]

private theorem norm_fderiv {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun z : E => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  ext v
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
  ring

variable (h : InitialBranch m p id f U Y)
include h

theorem field_norm (x : E) : ‖field Y x‖ = Y ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    simp [field_zero,h.pole]
  rw [field, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (h.nonneg _ (norm_nonneg _)),
    norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),mul_one]

theorem field_continuous : Continuous (field Y : E → E) := by
  have hc : Continuous (fun z : E => Y ‖z‖) :=
    h.cy.comp_continuous continuous_norm (fun _ => norm_nonneg _)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    change Tendsto (field Y) (𝓝 (0:E)) (𝓝 _)
    rw [field_zero,tendsto_zero_iff_norm_tendsto_zero]
    simp only [h.field_norm]
    simpa only [norm_zero,h.pole] using hc.tendsto (0:E)
  exact hc.continuousAt.neg.smul ((continuous_norm.continuousAt (x := x)).inv₀
    (norm_ne_zero_iff.mpr hx) |>.smul continuousAt_id)

variable (hR : 0 < R) (hU : ∀ t ∈ Icc 0 (2*R), 0 < U t)
include hR hU

theorem at_center : HasDerivWithinAt U 0 (Ici 0) 0 := by
  have hr : 0 < 2*R := by positivity
  have hs : Ioo 0 (2*R) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT hr
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 (2*R))
  · exact fun t ht => (h.du t ht.1
      (fun r hr' => hU r ⟨hr'.1,hr'.2.trans ht.2.le⟩)).differentiableAt.differentiableWithinAt
  · exact (h.cu 0 le_rfl).mono (fun x hx => hx.1.le)
  · exact hs
  · have hy : Tendsto (fun t => -Y t) (𝓝[>] 0) (𝓝 0) := by
      have h' : Tendsto Y (𝓝[>] 0) (𝓝 (Y 0)) :=
        (h.cy 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      simpa [h.pole] using h'.neg
    apply hy.congr'
    filter_upwards [hs] with t ht
    exact (h.du t ht.1 (fun r hr' => hU r ⟨hr'.1,hr'.2.trans ht.2.le⟩)).deriv.symm

theorem radial_fderiv {x : E} (hx : x ∈ ball (0:E) (2*R)) :
    HasFDerivAt (fun z : E => U ‖z‖) (innerSL ℝ (field Y x)) x := by
  by_cases h0 : x = 0
  · subst x
    have hn : Tendsto (fun z : E => ‖z‖) (𝓝 0) (𝓝[≥] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun z => norm_nonneg z)⟩
      simpa using (continuous_norm.tendsto (0:E))
    rw [field_zero,map_zero,hasFDerivAt_iff_tendsto]
    simpa only [Function.comp_def,norm_zero, sub_zero, smul_zero, norm_norm,
      zero_apply] using
      (hasDerivWithinAt_iff_tendsto.mp (h.at_center hR hU)).comp hn
  have hlt : ‖x‖ < 2*R := by simpa using hx
  have hd := h.du ‖x‖ (norm_pos_iff.mpr h0) (fun t ht => hU t ⟨ht.1,ht.2.trans hlt.le⟩)
  have he := hd.comp_hasFDerivAt x (norm_fderiv h0)
  have eq : innerSL ℝ (field Y x) = (-Y ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x) := by
    ext v
    simp only [field, innerSL_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul]
  rw [eq]
  exact he

theorem radial_C1 : ContDiffOn ℝ 1 (fun x : E => U ‖x‖) (ball (0:E) (2*R)) := by
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).mpr
  refine ⟨fun _ hx => (h.radial_fderiv hR hU hx).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr ?_⟩
  have hc : Continuous (fun x : E => innerSL ℝ (field Y x)) :=
    (innerSL ℝ (E := E)).continuous.comp h.field_continuous
  exact hc.continuousOn.congr fun _ hx => (h.radial_fderiv hR hU hx).fderiv

omit hR hU in
theorem flux_vector (x : E) : ‖field Y x‖ ^ (p-2) • field Y x =
    (-((Y ‖x‖) ^ (p-1))) • (‖x‖⁻¹ • x) := by
  rw [h.field_norm, field, smul_smul, mul_neg, ← Real.rpow_add_one'
    (h.nonneg _ (norm_nonneg _)) (show p-2+1 ≠ 0 by linarith [h.hp]),
    show p-2+1 = p-1 by ring]

end PLaplace.InitialBranch
end
