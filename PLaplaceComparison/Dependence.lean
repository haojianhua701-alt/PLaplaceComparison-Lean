module

public import PLaplaceComparison.FirstZero

@[expose] public section


/-!
# Continuous dependence at the singular initial point

First compare the signed fluxes by a constant factor exp((p-1)d).
The inequality 1-exp(-d) ≤ d then compares the speeds without a
positive lower bound on either speed. The proof also works at the pole.
-/

namespace PLaplace.InitialBranch
open Set

variable {m : ℕ} {p R : ℝ} {S f g U V Y Z : ℝ → ℝ}

theorem flux_continuity (h : InitialBranch m p S f U Y) (hc : ContinuousOn S (Ici 0)) :
    ContinuousOn (fun r => S r ^ m * Y r ^ (p-1)) (Ici 0) :=
  (hc.pow m).mul (h.cy.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr h.hp.le)))

theorem speed_difference (h : InitialBranch m p S f U Y) (k : InitialBranch m p S g V Z)
    (hc : ContinuousOn S (Ici 0)) (hs : ∀ r > 0, 0 < S r)
    (hu : ∀ t ∈ Icc 0 R, 0 < U t) (hv : ∀ t ∈ Icc 0 R, 0 < V t)
    {d : ℝ} (hf : ∀ t ∈ Icc 0 R, f (U t) ≤ Real.exp (d*(p-1))*g (V t))
    (hr : 0 ≤ R) : Y R - Z R ≤ Y R * d := by
  rcases hr.eq_or_lt with ho | hp
  · subst R
    simp [h.pole,k.pole]
  let c := Real.exp (d*(p-1))
  have hq := sub_pos.mpr h.hp
  have hm : MonotoneOn (fun r => c*(S r ^ m * Z r ^ (p-1)) - S r ^ m * Y r ^ (p-1))
      (Icc 0 R) := by
    have hd (r : ℝ) (ht : r ∈ Ioo 0 R) :=
      ((k.flux r ht.1 (fun t ht' => hv t ⟨ht'.1, ht'.2.trans ht.2.le⟩)).const_mul c).fun_sub
        (h.flux r ht.1 (fun t ht' => hu t ⟨ht'.1, ht'.2.trans ht.2.le⟩))
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact ((continuousOn_const.mul (k.flux_continuity hc)).sub
        (h.flux_continuity hc)).mono Icc_subset_Ici_self
    · rw [interior_Icc]
      exact fun r ht => (hd r ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro r ht
    rw [(hd r ht).deriv, mul_left_comm c]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hf r ⟨ht.1.le,ht.2.le⟩)
      (pow_nonneg (hs _ ht.1).le _))
  have hb := hm (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
  simp only [h.pole,k.pole,Real.zero_rpow hq.ne',mul_zero,sub_zero, mul_left_comm c] at hb
  have hpow := le_of_mul_le_mul_left (sub_nonneg.mp hb) (pow_pos (hs R hp) m)
  have hh : Y R ≤ Real.exp d * Z R := by
    apply (Real.rpow_le_rpow_iff (h.nonneg _ hr)
      (mul_nonneg (Real.exp_pos _).le (k.nonneg _ hr)) hq).mp
    rw [Real.mul_rpow (Real.exp_pos _).le (k.nonneg _ hr), ← Real.exp_mul]
    exact hpow
  have hy : Y R * Real.exp (-d) ≤ Z R := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact hh)
  linarith only [hy,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) (h.nonneg R hr)]

theorem barrier (h : InitialBranch m p S f U Y) (k : InitialBranch m p S g V Z)
    (hc : ContinuousOn S (Ici 0)) (hs : ∀ r > 0, 0 < S r)
    (hu : ∀ t ∈ Icc 0 R, 0 < U t) (hv : ∀ t ∈ Icc 0 R, 0 < V t)
    {L B A : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B) (ha : 0 ≤ A)
    (hY : ∀ t ∈ Icc 0 R, Y t ≤ B)
    (hf : ∀ t ∈ Icc 0 R, f (U t) ≤ Real.exp (L*|U t - V t| * (p-1))*g (V t))
    (hA : ∀ t ∈ Icc 0 R, |U t - V t| ≤ A*Real.exp (B*L*t))
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    V r - U r - A*Real.exp (B*L*r) ≤ V 0 - U 0 - A := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt (fun x => V x - U x - A*Real.exp (B*L*x))
        (-Z t - -Y t - A*(Real.exp (B*L*t)*(B*L))) t := by
    have d1 := (k.du t ht.1 (fun x hx => hv x ⟨hx.1,hx.2.trans ht.2.le⟩)).sub
      (h.du t ht.1 (fun x hx => hu x ⟨hx.1,hx.2.trans ht.2.le⟩))
    have d2 : HasDerivAt (fun x : ℝ => B*L*x) (B*L) t := by
      simpa using (hasDerivAt_id' t).const_mul (B*L)
    exact d1.sub (d2.exp.const_mul A)
  have hm : AntitoneOn (fun x => V x - U x - A*Real.exp (B*L*x)) (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact ((k.cu.sub h.cu).sub (continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)).mono
          Icc_subset_Ici_self
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(hd t ht).deriv]
    let d := L*(A*Real.exp (B*L*t))
    have hm' : ∀ x ∈ Icc 0 t, f (U x) ≤ Real.exp (d*(p-1))*g (V x) := by
      intro x hx
      have hx' : x ∈ Icc 0 R := ⟨hx.1,hx.2.trans ht.2.le⟩
      apply (hf _ hx').trans
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hl)
          (sub_nonneg.mpr h.hp.le))) (k.fpos _ (hv _ hx')).le
      exact (hA _ hx').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hb hl))) ha)
    have hh := h.speed_difference k hc hs
      (fun x hx => hu x ⟨hx.1,hx.2.trans ht.2.le⟩)
      (fun x hx => hv x ⟨hx.1,hx.2.trans ht.2.le⟩) hm' ht.1.le
    have hbound := hh.trans (mul_le_mul_of_nonneg_right (hY t ⟨ht.1.le,ht.2.le⟩)
      (show 0 ≤ d by unfold d; positivity))
    dsimp [d] at hbound
    linarith only [hbound]
  simpa using hm (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1

end PLaplace.InitialBranch
