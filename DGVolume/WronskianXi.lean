module

public import PLaplaceApplications

@[expose] public section

/-!
# Pohozaev positivity and the radial variation quotient

Write g = x S^β, μ = S^m, F = μ Y^(p-1), with Y = -V̇. Then g Y = x Vₓ.
The formula below uses p times the Green-coordinate Pohozaev function
to keep denominators out of its derivative.
-/

noncomputable section
namespace PLaplace.Phase.Wronskian
open Set

variable {R p : ℝ} {V Y F g μ f J h : ℝ → ℝ}

def pohozaev (p : ℝ) (V Y F g μ J : ℝ → ℝ) (r : ℝ) : ℝ :=
  (p-1) * F r * (g r * Y r - V r) + p * (g r * μ r) * J (V r)

/-- Profile equations on the open positive interval, with continuous
values at the pole and at the first zero. -/
structure Profile (R p : ℝ) (V Y F g μ f J h : ℝ → ℝ) : Prop where
  hp : 1 < p
  radius : 0 < R
  cV : ContinuousOn V (Icc 0 R)
  cY : ContinuousOn Y (Icc 0 R)
  cF : ContinuousOn F (Icc 0 R)
  cg : ContinuousOn g (Icc 0 R)
  cμ : ContinuousOn μ (Icc 0 R)
  cJ : ContinuousOn J (Ici 0)
  fpos : ∀ s > 0, 0 < f s
  Jpos : ∀ s > 0, 0 < J s
  Vpos : ∀ r ∈ Ico 0 R, 0 < V r
  Ypos : ∀ r ∈ Ioc 0 R, 0 < Y r
  Fpos : ∀ r ∈ Ioc 0 R, 0 < F r
  gpos : ∀ r ∈ Ioc 0 R, 0 < g r
  μpos : ∀ r ∈ Ioo 0 R, 0 < μ r
  endV : V R = 0
  poleF : F 0 = 0
  poleG : g 0 = 0
  zeroJ : J 0 = 0
  force : ∀ s > 0, p < s * f s / J s
  ratio : AntitoneOn (fun s => s * f s / J s) (Ioi 0)
  shape : StrictAntiOn h (Ioo 0 R)
  dJ : ∀ s > 0, HasDerivAt J (f s) s
  dV : ∀ r ∈ Ioo 0 R, HasDerivAt V (-Y r) r
  dF : ∀ r ∈ Ioo 0 R, HasDerivAt F (μ r * f (V r)) r
  dA : ∀ r ∈ Ioo 0 R, HasDerivAt (fun t => g t * μ t) ((h r - 1) * μ r) r
  dZ : ∀ r ∈ Ioo 0 R, HasDerivAt (fun t => g t * Y t)
    (-Y r + g r * μ r * f (V r) * Y r / ((p-1) * F r)) r

namespace Profile

variable (j : Profile R p V Y F g μ f J h)
include j

theorem decreasing : StrictAntiOn V (Icc 0 R) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) j.cV
  rw [interior_Icc]
  intro r hr
  rw [(j.dV r hr).deriv]
  exact neg_neg_of_pos (j.Ypos r (Ioo_subset_Ioc_self hr))

theorem pohozaev_deriv (r : ℝ) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (pohozaev p V Y F g μ J)
      ((p * (h r - 1) - (p-1) * (V r * f (V r) / J (V r))) * μ r * J (V r)) r := by
  have hv := j.Vpos r (Ioo_subset_Ico_self hr)
  have hj := j.Jpos _ hv
  have hf := j.Fpos r (Ioo_subset_Ioc_self hr)
  have hp := sub_pos.mpr j.hp
  have h1 := ((j.dF r hr).const_mul (p-1)).fun_mul ((j.dZ r hr).fun_sub (j.dV r hr))
  have h2 := ((j.dA r hr).const_mul p).fun_mul ((j.dJ _ hv).comp r (j.dV r hr))
  refine (h1.fun_add h2).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

theorem pohozaev_pos : ∀ t ∈ Ioc 0 R, 0 < pohozaev p V Y F g μ J t := by
  let H (t : ℝ) := p * (h t - 1) - (p-1) * (V t * f (V t) / J (V t))
  let P := pohozaev p V Y F g μ J
  have hp := zero_lt_one.trans j.hp
  have hp' := sub_pos.mpr j.hp
  have hc : ContinuousOn P (Icc 0 R) := by
    have hV : MapsTo V (Icc 0 R) (Ici 0) := by
      intro x hx
      rcases hx.2.eq_or_lt with he | hl
      · rw [he,j.endV]; exact le_rfl
      exact (j.Vpos x ⟨hx.1,hl⟩).le
    exact ((continuousOn_const.mul j.cF).mul ((j.cg.mul j.cY).sub j.cV)).add
      ((continuousOn_const.mul (j.cg.mul j.cμ)).mul (j.cJ.comp j.cV hV))
  have hanti : StrictAntiOn H (Ioo 0 R) := by
    intro x hx y hy hxy
    have hle := j.ratio (j.Vpos y (Ioo_subset_Ico_self hy)) (j.Vpos x (Ioo_subset_Ico_self hx))
      (j.decreasing (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy).le
    dsimp only at hle
    have hlt := mul_lt_mul_of_pos_left (j.shape hx hy hxy) hp
    unfold H
    linarith only [hlt,mul_le_mul_of_nonneg_left hle hp'.le]
  have h0 : P 0 = 0 := by simp [P,pohozaev,j.poleF,j.poleG]
  have hR : 0 < P R := by
    have he : R ∈ Ioc (0:ℝ) R := ⟨j.radius,le_rfl⟩
    simp only [P,pohozaev,j.endV,j.zeroJ,sub_zero,mul_zero,add_zero]
    exact mul_pos (mul_pos hp' (j.Fpos _ he)) (mul_pos (j.gpos _ he) (j.Ypos _ he))
  have hd (r : ℝ) (hr : r ∈ Ioo 0 R) :
      deriv P r = H r * μ r * J (V r) := (j.pohozaev_deriv r hr).deriv
  intro t ht
  rcases ht.2.eq_or_lt with he | htR
  · rw [he]; exact hR
  have ht' : t ∈ Ioo 0 R := ⟨ht.1,htR⟩
  rcases le_total 0 (H t) with htH | htH
  · have hinc : StrictMonoOn P (Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hc.mono (fun _ hx => ⟨hx.1,hx.2.trans ht.2⟩))
      rw [interior_Icc]
      intro r hr
      have hr' : r ∈ Ioo 0 R := ⟨hr.1,hr.2.trans htR⟩
      rw [hd _ hr']
      exact mul_pos (mul_pos (htH.trans_lt (hanti hr' ht' hr.2)) (j.μpos _ hr'))
        (j.Jpos _ (j.Vpos r (Ioo_subset_Ico_self hr')))
    exact h0.symm.trans_lt (hinc (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1)
  have hdec : StrictAntiOn P (Icc t R) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hc.mono (fun _ hx => ⟨ht.1.le.trans hx.1,hx.2⟩))
    rw [interior_Icc]
    intro r hr
    have hr' : r ∈ Ioo 0 R := ⟨ht.1.trans hr.1,hr.2⟩
    rw [hd _ hr']
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos ((hanti ht' hr' hr.1).trans_le htH) (j.μpos _ hr'))
      (j.Jpos _ (j.Vpos r (Ioo_subset_Ico_self hr')))
  exact hR.trans (hdec (left_mem_Icc.mpr htR.le) (right_mem_Icc.mpr htR.le) htR)

/-- Multiplication by (p−1)F eliminates the apparent distinction
between ξ above and below one. The numerator is the sum of two
strictly positive terms. -/
theorem xi_deriv_pos (r : ℝ) (hr : r ∈ Ioo 0 R) :
    0 < deriv (fun t => g t * Y t / V t) r := by
  have hr' := Ioo_subset_Ioc_self hr
  have hv := j.Vpos _ (Ioo_subset_Ico_self hr)
  have hf := j.Fpos _ hr'
  have hp := sub_pos.mpr j.hp
  have hl := (lt_div_iff₀ (j.Jpos _ hv)).mp (j.force _ hv)
  have he := mul_pos (mul_pos (j.gpos _ hr') (j.μpos _ hr)) (sub_pos.mpr hl)
  rw [((j.dZ r hr).fun_div (j.dV r hr) hv.ne').deriv]
  apply div_pos _ (pow_pos hv _)
  have hsum := mul_pos (j.Ypos _ hr') (add_pos (j.pohozaev_pos _ hr') he)
  apply pos_of_mul_pos_right _ (mul_pos hp hf).le
  convert hsum using 1
  unfold pohozaev
  field_simp
  ring

theorem xi_strictMono : StrictMonoOn (fun t => g t * Y t / V t) (Ioo 0 R) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact ((j.cg.mul j.cY).mono Ioo_subset_Icc_self).div
      (j.cV.mono Ioo_subset_Icc_self) (fun t ht => (j.Vpos _ (Ioo_subset_Ico_self ht)).ne')
  rw [isOpen_Ioo.interior_eq]
  exact j.xi_deriv_pos

end Profile
end PLaplace.Phase.Wronskian
