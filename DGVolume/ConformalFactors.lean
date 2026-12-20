module

public import PLaplaceApplications

@[expose] public section
/-! # Derivatives of radial logarithmic factors -/
noncomputable section
namespace PLaplace.Conformal
open Set Filter Topology MeasureTheory Flux
variable {K n p t T : ℝ} {ω : ℝ → ℝ}

/-- The radial sign follows from the differential inequality and
divergence of length at the inner end alone. -/
theorem factor_negative (hk : 0 < K) (hp : 1 < p) (ht : 0 < t)
    (hω : ContDiffOn ℝ 2 ω (Ioi 0))
    (hr : ∀ x, 0 < x → radial n p ((n-1)*(C K x / S K x)) (deriv ω x)
      (deriv (deriv ω) x) ≤ 0)
    (hdiv : ∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x)) :
    deriv ω t < 0 := by
  let P := fun u => ∫ x in (1:ℝ)..u, Real.exp (ω x)
  let H := fun u => S K u ^ ((n-1)/(p-1))
  have hP (u : ℝ) (hu : 0 < u) : HasDerivAt P (Real.exp (ω u)) u := by
    have hc (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : ContinuousAt (fun y => Real.exp (ω y)) x :=
      (hω.contDiffAt (Ioi_mem_nhds hx)).continuousAt.rexp
    have hi := (continuousOn_of_forall_continuousAt hc).mono
      (ordConnected_Ioi.uIcc_subset (show (1:ℝ) ∈ Ioi (0:ℝ) from one_pos) hu)
    exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc u hu) (hc u hu)
  have hH (x : ℝ) (hx : 0 < x) :
      HasDerivAt H ((n-1)*(C K x / S K x)/(p-1)*H x) x := by
    have hs := s_pos hk hx
    refine ((s_deriv hk x).rpow_const (p := (n-1)/(p-1)) (Or.inl hs.ne')).congr_deriv ?_
    dsimp [H]
    rw [Real.rpow_sub_one hs.ne']
    ring
  refine complete_factor_decreases hp hP ?_ ?_ hH
    (fun x hx => Real.rpow_pos_of_pos (s_pos hk hx) _) hr ?_ ht
  · intro x hx
    exact ((hω.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  · intro x hx
    have hd : ContDiffAt ℝ 1 (deriv ω) x :=
      Normal.part_regularAt (n := 1) (hω.contDiffAt (Ioi_mem_nhds hx)) 1
    exact (hd.differentiableAt (by norm_num)).hasDerivAt
  · intro M
    obtain ⟨s,hs,hs',hm⟩ := hdiv M
    refine ⟨s,hs,hs',?_⟩
    dsimp [P]
    rw [intervalIntegral.integral_same,zero_sub,← intervalIntegral.integral_symm]
    exact hm

private theorem log_ratio {a q : ℝ} {L D : ℝ → ℝ}
    (ha : 0 < a) (hl : 0 < L t) (hL : ContDiffAt ℝ 2 L t)
    (hd : ∀ y, HasDerivAt L (D y) y) (hdd : HasDerivAt D (q * D t) t) :
    let g := fun y => Real.log a - Real.log (L y)
    ContDiffAt ℝ 2 g t ∧ Real.exp (2*g t) = (a/L t)^2 ∧
    deriv g t = -(D t / L t) ∧ deriv (deriv g) t = q * deriv g t + deriv g t ^ 2 := by
  intro g
  have he : deriv g =ᶠ[𝓝 t] fun y => -(D y / L y) := by
    filter_upwards [hL.continuousAt.eventually (lt_mem_nhds hl)] with y hy
    exact (((hd y).log (ne_of_gt hy)).const_sub (Real.log a)).deriv
  refine ⟨contDiffAt_const.sub (hL.log hl.ne'),?_,he.self_of_nhds,?_⟩
  · rw [two_mul,Real.exp_add,show Real.exp (g t) = a/L t by
      rw [show g t = Real.log a - Real.log (L t) from rfl,
        Real.exp_sub,Real.exp_log ha,Real.exp_log hl],sq]
  · have hd' : HasDerivAt (fun y => -(D y / L y))
        (-((q * D t * L t - D t * D t) / L t ^ 2)) t :=
      (hdd.div (hd t) hl.ne').neg
    rw [he.deriv_eq,hd'.deriv,he.self_of_nhds]
    field_simp
    ring

def hemisphereLog (K t : ℝ) := Real.log 1 - Real.log (C K t)

def ballLog (K T t : ℝ) := Real.log (Real.sinh (K*T)) - Real.log (C K T - C K t)

private theorem c_s (hk : 0 < K) (t : ℝ) : (C K t)^2 - K^2*(S K t)^2 = 1 := by
  unfold S C
  rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 hk.ne')]
  exact Real.cosh_sq_sub_sinh_sq _

theorem hemisphere_derivatives (hk : 0 < K) (ht : 0 < t) :
    let d := K^2 * S K t / C K t
    let q := C K t / S K t
    let r := (1 / C K t)^2
    0 < d ∧ q * d = K^2 ∧ K^2 * (1+r) = 2*K^2 - d^2 ∧
      ContDiffAt ℝ 2 (hemisphereLog K) t ∧ Real.exp (2 * hemisphereLog K t) = r ∧
      deriv (hemisphereLog K) t = -d ∧
      deriv (deriv (hemisphereLog K)) t = q * (-d) + (-d)^2 := by
  have hs := s_pos hk ht
  have hc := c_pos K t
  have hL : ContDiffAt ℝ 2 (C K) t := (contDiffAt_const.mul contDiffAt_id).cosh
  have hD : HasDerivAt (fun y => K^2 * S K y) ((C K t / S K t) * (K^2 * S K t)) t := by
    refine ((s_deriv hk t).const_mul (K^2)).congr_deriv ?_
    field_simp
  obtain ⟨hω,he,hd,hd'⟩ := log_ratio one_pos hc hL (c_deriv hk) hD
  rw [hd] at hd'
  exact ⟨by positivity,by field_simp,by
    field_simp
    linear_combination -c_s hk t,hω,he,hd,hd'⟩

theorem ball_derivatives (hk : 0 < K) (ht : 0 < t) (hT : t < T) :
    let d := K^2 * S K t / (C K T - C K t)
    let q := C K t / S K t
    let r := (Real.sinh (K*T) / (C K T - C K t))^2
    0 < d ∧ K^2 * (r-1) = 2*q*d + d^2 ∧
      ContDiffAt ℝ 2 (ballLog K T) t ∧ Real.exp (2 * ballLog K T t) = r ∧
      deriv (ballLog K T) t = d ∧
      deriv (deriv (ballLog K T)) t = q * d + d^2 := by
  have hs := s_pos hk ht
  have hc := c_pos K t
  have hl : 0 < C K T - C K t := sub_pos.mpr (Real.cosh_strictMonoOn
    (mul_pos hk ht).le (mul_pos hk (ht.trans hT)).le (mul_lt_mul_of_pos_left hT hk))
  have ha := Real.sinh_pos_iff.mpr (mul_pos hk (ht.trans hT))
  have hL : ContDiffAt ℝ 2 (fun x => C K T - C K x) t :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id).cosh
  have hD : HasDerivAt (fun y => -(K^2 * S K y))
      ((C K t / S K t) * (-(K^2 * S K t))) t := by
    refine ((s_deriv hk t).const_mul (K^2)).neg.congr_deriv ?_
    field_simp
  obtain ⟨hω,he,hd,hd'⟩ := log_ratio (L := fun x => C K T - C K x) ha hl hL
    (fun y => (c_deriv hk y).const_sub (C K T)) hD
  rw [neg_div,neg_neg] at hd
  rw [hd] at hd'
  refine ⟨by positivity,?_,hω,he,hd,hd'⟩
  have hT' : C K T ^ 2 - Real.sinh (K*T)^2 = 1 := Real.cosh_sq_sub_sinh_sq _
  field_simp
  linear_combination c_s hk t - hT'

end PLaplace.Conformal
end
