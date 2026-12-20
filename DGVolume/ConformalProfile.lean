module

public import PLaplaceApplications

@[expose] public section

/-! # Differentiability and curvature coefficients of a positive radial solution -/
noncomputable section
namespace PLaplace.Normal.LocalData
open Set Filter Topology Flux Hyperbolic Existence

variable {m : ℕ} {p K t : ℝ} {U Y f : ℝ → ℝ}

/-- Away from the pole the flux is positive. Its equation gives a second
derivative, after which taking the positive real power gives two
derivatives of the speed. -/
theorem profile_smooth (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (ht : 0 < t) (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    ContDiffAt ℝ 3 U t := by
  have hu : ContDiffAt ℝ 1 U t := by
    apply contDiffAt_one_iff.mpr
    refine ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (-Y x),Ioi 0,Ioi_mem_nhds ht,?_,
      fun x hx => (h.du x hx).hasFDerivAt⟩
    intro x hx
    have hh : ContDiffAt ℝ 1 (fun r : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight r) (-Y x) :=
      contDiffAt_const.smulRight contDiffAt_id
    exact hh.continuousAt.comp_continuousWithinAt (f := fun r => -Y r)
      (h.cy.neg.mono Ioi_subset_Ici_self x hx)
  have hs : ContDiffAt ℝ 2 (fun x => S K x ^ m) t := by
    exact (((contDiffAt_const.mul contDiffAt_id).sinh).div_const K).pow m
  have hs' := hs.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hF : ContDiffAt ℝ 2 (fun x => S K x ^ m * Y x ^ (p-1)) t := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n:=1)).mpr
    refine ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (S K x ^ m * f (U x)),
      ⟨Ioi 0,Ioi_mem_nhds ht,fun x hx => (h.flux x hx).hasFDerivAt⟩,?_⟩
    have hft := hf.contDiffAt (Ioi_mem_nhds (h.pos _ ht.le))
    exact contDiffAt_const.smulRight (hs'.mul (hft.comp _ hu))
  have hp := sub_pos.mpr h.hp
  have hP : ContDiffAt ℝ 2 (fun x => Y x ^ (p-1)) t := by
    refine (hF.div hs (pow_pos (s_pos hk ht) m).ne').congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with x hx
    exact (mul_div_cancel_left₀ _ (pow_pos (s_pos hk hx) m).ne').symm
  have hy : ContDiffAt ℝ 2 Y t := by
    refine (hP.rpow_const_of_ne (p := (p-1)⁻¹)
      (Real.rpow_pos_of_pos (speed_pos h hk ht) _).ne').congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with x hx
    rw [← Real.rpow_mul (h.nonneg _ hx.le),mul_inv_cancel₀ hp.ne',Real.rpow_one]
  apply (contDiffAt_succ_iff_hasFDerivAt (n:=2)).mpr
  refine ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (-Y x),
    ⟨Ioi 0,Ioi_mem_nhds ht,fun x hx => (h.du x hx).hasFDerivAt⟩,?_⟩
  exact contDiffAt_const.smulRight hy.neg

/-- The coefficients used by the conformal estimates are recovered
from the radial equation and the strict model flux estimate. -/
theorem profile_coefficients (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (ht : 0 < t) (hf : ContDiffOn ℝ 1 f (Ioi 0)) :
    deriv U t < 0 ∧ rate p U f t = (m:ℝ) * (C K t / S K t) ∧
      0 < source p U f t ∧ source p U f t < ((m:ℝ)+1) * (C K t / S K t) := by
  have ha : deriv U t < 0 := by
    rw [(h.du _ ht).deriv]
    exact neg_neg_of_pos (speed_pos h hk ht)
  have hr := radial_rate_near (p := p) (f := f) h.hm hk.le ht
      (profile_smooth h hk ht hf) ha
  have he : ∀ᶠ x in 𝓝 t, HasDerivAt (fun s => weight K s ^ m * |deriv U s| ^ (p-1))
      (weight K x ^ m * f (U x)) x := by
    rw [weight_hyperbolic hk]
    filter_upwards [lt_mem_nhds ht] with x hx
    apply (h.flux x hx).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with r hr'
    rw [abs_deriv_eq h hr']
  have hr' := (hr he).self_of_nhds
  rw [weight_hyperbolic hk] at hr'
  have hq : ((m:ℝ)+1) * K / Real.tanh (K*t) =
      ((m:ℝ)+1) * (C K t / S K t) := by
    rw [C,S,Real.tanh_eq_sinh_div_cosh,div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  obtain ⟨hf₁,hf₂⟩ := Hyperbolic.lemma_4_9 h hk ht
  exact ⟨ha,hr',div_pos (h.fpos _ (h.pos t ht.le))
    (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _),(hf₁.trans_lt hf₂).trans_eq hq⟩

end PLaplace.Normal.LocalData
end
