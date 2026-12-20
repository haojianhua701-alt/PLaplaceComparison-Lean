module

public import WronskianSign
public import WronskianXi
public import Elasticity

@[expose] public section

/-! # The Wronskian equations obtained from the profile and linearization -/

noncomputable section
namespace PLaplace.Phase.Wronskian
open Set

variable {R p : ℝ} {V Y F g μ f J h φ P : ℝ → ℝ}

/-- The only independent variation is φ with flux P. The other two
fluxes and the quotient monotonicity follow from the profile. -/
theorem Profile.variation (j : Profile R p V Y F g μ f J h)
    (hh : ∀ t ∈ Ioo 0 R, p < h t)
    (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (he : ∀ s > 0, 0 < elasticity f p s) (hem : AntitoneOn (elasticity f p) (Ioi 0))
    (hcφ : ContinuousOn φ (Icc 0 R)) (hcP : ContinuousOn P (Icc 0 R))
    (hφ : φ 0 = 1) (hP : P 0 = 0)
    (hdφ : ∀ t ∈ Ioo 0 R, HasDerivAt φ (P t * Y t / ((p-1) * F t)) t)
    (hdP : ∀ t ∈ Ioo 0 R, HasDerivAt P (-(μ t * deriv f (V t) * φ t)) t) :
    Data R p φ V (fun t => g t * Y t) (fun t => (p-1) * F t / Y t)
      (fun t => μ t * f (V t)) (fun t => μ t * deriv f (V t))
      h (fun t => elasticity f p (V t)) P (fun t => -(p-1) * F t)
      (fun t => -(p-1) * F t + g t * μ t * f (V t)) := by
  have hp := sub_pos.mpr j.hp
  have hcD : ContinuousOn (fun t => -(p-1) * F t) (Icc 0 R) :=
    continuousOn_const.mul j.cF
  have hv (t : ℝ) (ht : t ∈ Ioo 0 R) := j.Vpos t (Ioo_subset_Ico_self ht)
  have hy (t : ℝ) (ht : t ∈ Ioo 0 R) := j.Ypos t (Ioo_subset_Ioc_self ht)
  have hF (t : ℝ) (ht : t ∈ Ioo 0 R) := j.Fpos t (Ioo_subset_Ioc_self ht)
  have hdf (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt f (deriv f (V t)) (V t) :=
    ((hf.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds (hv t ht))).hasDerivAt
  have hR : R ∈ Ioc (0:ℝ) R := ⟨j.radius,le_rfl⟩
  refine {
    radius := j.radius
    cφ := hcφ
    cV := j.cV
    cZ := j.cg.mul j.cY
    cP := hcP
    cD := hcD
    cL := ?_
    initial := hφ
    poleP := hP
    poleD := by simp [j.poleF]
    poleL := by simp [j.poleF,j.poleG]
    positive := hv
    zeroV := j.endV
    endZ := mul_pos (j.gpos R hR) (j.Ypos R hR)
    xi := j.xi_strictMono.monotoneOn
    bpos := fun t ht => div_pos (mul_pos hp (hF _ ht)) (hy _ ht)
    qpos := fun t ht => mul_pos (j.μpos t ht) (j.fpos _ (hv _ ht))
    hpos := hh
    epos := fun t ht => he _ (hv _ ht)
    hanti := j.shape
    emono := ?_
    dφ := ?_
    dV := ?_
    dZ := ?_
    dP := hdP
    dD := ?_
    dL := ?_
  }
  · have hfc : ContinuousOn (fun t => f (V t)) (Ico 0 R) :=
      hf.continuousOn.comp (j.cV.mono Ico_subset_Icc_self) (fun t ht => j.Vpos t ht)
    exact (hcD.mono Ico_subset_Icc_self).add
      (((j.cg.mul j.cμ).mono Ico_subset_Icc_self).mul hfc)
  · intro x hx y hy' hxy
    exact hem (hv _ hy') (hv _ hx) (j.decreasing.antitoneOn
      (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy') hxy)
  · intro t ht
    refine (hdφ t ht).congr_deriv ?_
    rw [div_div_eq_mul_div]
  · intro t ht
    have hf' := hF t ht
    have hy' := hy t ht
    refine (j.dV t ht).congr_deriv ?_
    field_simp
  · intro t ht
    have hf' := hF t ht
    have hy' := hy t ht
    refine (j.dZ t ht).congr_deriv ?_
    field_simp
  · intro t ht
    have heq := ((hasDerivAt_id' (V t)).fun_mul (hdf t ht)).unique
      (elasticity_product p hf j.fpos (hv t ht))
    refine ((j.dF t ht).const_mul (-(p-1))).congr_deriv ?_
    linarith only [congrArg (fun x => μ t * x) heq]
  · intro t ht
    have hd := ((j.dF t ht).const_mul (-(p-1))).fun_add
      ((j.dA t ht).fun_mul ((hdf t ht).comp t (j.dV t ht)))
    exact hd.congr_deriv (by simp only [Function.comp_apply]; ring)

end PLaplace.Phase.Wronskian
