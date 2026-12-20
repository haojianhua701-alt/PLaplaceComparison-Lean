module

public import PLaplaceComparison.Radial

@[expose] public section


/-!
# The hyperbolic radial equation

The initial conditions and divergence equation are those in `Radial`.
We derive the sign of the speed from the flux and identify both integrals
in Lemma 4.9 with interval integrals. All differentiations of the equation
take place at positive radii.
-/

namespace PLaplace.Hyperbolic

open Set Filter Topology Flux
noncomputable section

variable {m : ℕ} {p K : ℝ} {f U Y : ℝ → ℝ}
  (h : Radial m p (S K) f U Y) (hk : 0 < K)

include h hk

theorem flux_continuous :
    ContinuousOn (fun t => S K t ^ m * Y t ^ (p - 1)) (Ici 0) := by
  have hS : Continuous (S K) := continuous_iff_continuousAt.mpr
    fun t => (s_deriv hk t).continuousAt
  exact (hS.pow m).continuousOn.mul
    (h.cy.rpow_const fun _ _ => Or.inr (sub_nonneg.mpr h.hp.le))

theorem speed_pos {r : ℝ} (hr : 0 < r) : 0 < Y r := by
  have hinc : StrictMonoOn (fun t => S K t ^ m * Y t ^ (p - 1)) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (flux_continuous h hk)
    intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 < t := ht
    rw [(h.flux t ht').deriv]
    exact mul_pos (pow_pos (s_pos hk ht') m) (h.fpos _ (h.pos t ht'.le))
  have hlt := hinc le_rfl hr.le hr
  dsimp only at hlt
  apply lt_of_le_of_ne (h.nonneg r hr.le)
  intro he
  rw [h.pole, ← he, Real.zero_rpow (sub_pos.mpr h.hp).ne', mul_zero, mul_zero] at hlt
  exact lt_irrefl _ hlt

theorem decreasing : StrictAntiOn U (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) h.cu
  intro t ht
  rw [interior_Ici] at ht
  rw [(h.du t ht).deriv]
  exact neg_neg_of_pos (speed_pos h hk ht)

omit h in
theorem area_deriv {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => S K t ^ m)
      ((m : ℝ) * (C K r / S K r) * S K r ^ m) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have a := (s_deriv hk r).pow (m + 1)
  convert a using 1
  rw [Nat.add_sub_cancel, pow_succ]
  have hs := s_pos hk hr
  field_simp


theorem speed_power_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => Y t ^ (p - 1))
      (f (U r) - (m : ℝ) * (C K r / S K r) * Y r ^ (p - 1)) r := by
  have hs := s_pos hk hr
  have a := (h.flux r hr).div (area_deriv hk h.hm hr) (pow_pos hs m).ne'
  have b := a.congr_of_eventuallyEq
    (f₁ := fun t => Y t ^ (p - 1)) (by
      filter_upwards [lt_mem_nhds hr] with t ht
      exact (mul_div_cancel_left₀ _ (pow_pos (s_pos hk ht) m).ne').symm)
  convert b using 1
  field_simp


/-- The flux differentiated on the open radial interval equals the accumulated
source. The extension is used only to differentiate an integral at its endpoint. -/
theorem flux_identity {r : ℝ} (hr : 0 < r) :
    (∫ t in (0 : ℝ)..r, S K t ^ m * f (U (max t 0))) = S K r ^ m * Y r ^ (p - 1) := by
  have hS : Continuous (S K) := continuous_iff_continuousAt.mpr
    fun t => (s_deriv hk t).continuousAt
  have hu : Continuous (fun t : ℝ => U (max t 0)) :=
    h.cu.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have hh : Continuous (fun t : ℝ => S K t ^ m * f (U (max t 0))) :=
    (hS.pow m).mul (h.fc.comp_continuous hu (fun t => h.pos _ (le_max_right _ _)))
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t => S K t ^ m * f (U (max t 0)))
    hr.le ((flux_continuous h hk).mono Icc_subset_Ici_self)
    (fun x hx => by
      simp only [max_eq_left hx.1.le]
      exact h.flux x hx.1)
    (hh.intervalIntegrable 0 r)
  simpa only [h.pole, Real.zero_rpow (sub_pos.mpr h.hp).ne', mul_zero, sub_zero] using heq

/-- Lemma 4.9 for the actual radial volume and source, with m = n-1. -/
theorem lemma_4_9 {r : ℝ} (hr : 0 < r) :
    f (U r) / |deriv U r| ^ (p - 1) ≤ S K r ^ m / (∫ t in (0 : ℝ)..r, S K t ^ m) ∧
    S K r ^ m / (∫ t in (0 : ℝ)..r, S K t ^ m) <
      ((m : ℝ) + 1) * K / Real.tanh (K*r) := by
  let g (t : ℝ) := f (U (max t 0))
  have hS : Continuous (S K) := continuous_iff_continuousAt.mpr
    fun t => (s_deriv hk t).continuousAt
  have hu : Continuous (fun t : ℝ => U (max t 0)) :=
    h.cu.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have hg : Continuous g := h.fc.comp_continuous hu (fun t => h.pos _ (le_max_right _ _))
  have hganti : AntitoneOn g (Icc 0 r) := by
    intro x hx y hy hxy
    unfold g
    rw [max_eq_left hx.1, max_eq_left hy.1]
    exact h.fmono (h.pos y hy.1) (h.pos x hx.1)
      ((decreasing h hk).antitoneOn hx.1 hy.1 hxy)
  have hgpos : 0 < g r := h.fpos _ (h.pos _ (le_max_right _ _))
  have cmp := (Flux.lemma_4_9 hk hr m (g := g)
    (V := fun s => ∫ t in (0 : ℝ)..s, S K t ^ m)
    (Z := fun s => ∫ t in (0 : ℝ)..s, S K t ^ m * g t)
    (y := Y r ^ (p-1))
    hgpos hganti (by simp) (by simp)
    (fun x _ => ((hS.pow m).integral_hasStrictDerivAt 0 x).hasDerivAt)
    (fun x _ => (((hS.pow m).mul hg).integral_hasStrictDerivAt 0 x).hasDerivAt)
    (flux_identity h hk hr)).2
  rw [(h.du r hr).deriv, abs_neg, abs_of_pos (speed_pos h hk hr)]
  change f (U r) / _ ≤ _ ∧ _ < _
  have hg' : g r = f (U r) := by simp [g, max_eq_left hr.le]
  rw [hg'] at cmp
  refine ⟨cmp.1, cmp.2.trans_eq ?_⟩
  unfold S C
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

omit h in
theorem shape_decreasing :
    StrictAntiOn (fun t => C K t / S K t) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t => C K t / S K t)
        ((K^2 * S K x * S K x - C K x * C K x) / S K x ^ 2) x :=
    (c_deriv hk x).div (s_deriv hk x) (s_pos hk hx).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(hd x hx').deriv]
  apply div_neg_of_neg_of_pos _ (pow_pos (s_pos hk hx') 2)
  have hSS : K ^ 2 * S K x * S K x = Real.sinh (K*x)^2 := by
    unfold S
    field_simp

  rw [hSS]
  unfold C
  nlinarith only [Real.cosh_sq_sub_sinh_sq (K * x)]

/-- A uniform positive lower bound on U would yield a uniform positive
lower bound on its speed on the whole tail. -/
theorem speed_tail_of_lower {a : ℝ} (ha : 0 < a) (hl : ∀ t ≥ 1, a ≤ U t) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ≥ 1, c ≤ Y t := by
  let L := (m : ℝ) * (C K 1 / S K 1)
  have hs := s_pos hk zero_lt_one
  have hL : 0 < L := mul_pos (Nat.cast_pos.mpr h.hm) (div_pos (c_pos _ _) hs)
  let d := min (Y 1 ^ (p - 1)) (f a / L)
  have hd : 0 < d := lt_min (Real.rpow_pos_of_pos (speed_pos h hk zero_lt_one) _)
    (div_pos (h.fpos a ha) hL)
  have hfd : L * d ≤ f a := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (min_le_right _ _)
  let P (t : ℝ) := S K t ^ m * Y t ^ (p - 1) - S K t ^ m * d
  let P' (t : ℝ) := S K t ^ m * f (U t) -
    (m : ℝ) * (C K t / S K t) * S K t ^ m * d
  have hPd (t : ℝ) (ht : 1 ≤ t) : HasDerivAt P (P' t) t :=
    (h.flux t (zero_lt_one.trans_le ht)).sub
      ((area_deriv hk h.hm (zero_lt_one.trans_le ht)).mul_const d)
  have hm : MonotoneOn P (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (hPd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hPd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have hx' : 1 ≤ x := interior_subset hx
    have hx0 := zero_lt_one.trans_le hx'
    rw [(hPd x hx').deriv]
    have hLt : (m : ℝ) * (C K x / S K x) ≤ L :=
      mul_le_mul_of_nonneg_left ((shape_decreasing hk).antitoneOn (by simp) hx0 hx')
        (Nat.cast_nonneg _)
    have hf : (m : ℝ) * (C K x / S K x) * d ≤ f (U x) :=
      ((mul_le_mul_of_nonneg_right hLt hd.le).trans hfd).trans
        (h.fmono ha (h.pos x hx0.le) (hl x hx'))
    unfold P'
    exact sub_nonneg.mpr (by
      rw [mul_comm ((m : ℝ) * _), mul_assoc]
      exact mul_le_mul_of_nonneg_left hf (pow_nonneg (s_pos hk hx0).le _))
  have hP : 0 ≤ P 1 :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg hs.le _))
  have hp := sub_pos.mpr h.hp
  refine ⟨d ^ (p-1)⁻¹, Real.rpow_pos_of_pos hd _, fun t ht => ?_⟩
  have hlt := zero_lt_one.trans_le ht
  have hx : d ≤ Y t ^ (p - 1) := by
    exact (le_of_mul_le_mul_left (sub_nonneg.mp (hP.trans (hm le_rfl ht ht)))
      (pow_pos (s_pos hk hlt) _))
  have ht' := Real.rpow_le_rpow hd.le hx (inv_nonneg.mpr hp.le)
  rwa [Real.rpow_rpow_inv (h.nonneg t hlt.le) hp.ne'] at ht'

/-- An entire positive branch tends to zero. -/
theorem tendsto_zero : Tendsto U atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact ha.trans (h.pos x hx)
  have hex : ∃ t ≥ (1 : ℝ), U t < a := by
    by_contra! hlow
    obtain ⟨c, hc, hb⟩ := speed_tail_of_lower h hk ha hlow
    let b := U 1 / c + 2
    have hp := h.pos 1 zero_le_one
    have hb1 : 1 < b := by
      unfold b
      linarith [div_pos hp hc]
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope U (fun t => -Y t) hb1
      (h.cu.mono (fun _ hy => zero_le_one.trans hy.1))
      (fun t ht => h.du t (zero_lt_one.trans ht.1))
    have hi : (U b - U 1) / (b - 1) ≤ -c := by
      rw [← he]
      exact neg_le_neg (hb x hx.1.le)
    have heq : -c * (b - 1) = -U 1 - c := by
      unfold b
      field_simp
      ring
    linarith [(div_le_iff₀ (sub_pos.mpr hb1)).mp hi, h.pos b (zero_le_one.trans hb1.le)]
  obtain ⟨t, ht, he⟩ := hex
  filter_upwards [eventually_ge_atTop t] with x hx
  exact ((decreasing h hk).antitoneOn (zero_le_one.trans ht)
    (zero_le_one.trans (ht.trans hx)) hx).trans_lt he

omit hk in
/-- The derivative of the accumulated potential for the actual source. -/
theorem potential_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u => ∫ x in u..U 0, f x) (-f s) s := by
  have hb := h.pos 0 le_rfl
  have hsub : uIcc s (U 0) ⊆ Ioi 0 := by
    intro x hx
    exact (lt_min hs hb).trans_le hx.1
  exact intervalIntegral.integral_hasDerivAt_left
    (h.fc.mono hsub).intervalIntegrable
    (h.fc.stronglyMeasurableAtFilter isOpen_Ioi _ hs)
    (h.fc.continuousAt (isOpen_Ioi.mem_nhds hs))

/-- Differentiating the p-th power of the speed on the open ray. -/
theorem energy_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => Y t ^ p)
      ((f (U r) - (m : ℝ) * (C K r / S K r) * Y r ^ (p - 1)) *
      (p / (p - 1)) * Y r) r := by
  have hp : 0 < p - 1 := sub_pos.mpr h.hp
  have hy := speed_pos h hk hr
  have hQ := (speed_power_deriv h hk hr).rpow_const (p := p/(p-1))
    (Or.inl (Real.rpow_pos_of_pos hy (p-1)).ne')
  have he : p / (p - 1) - 1 = (p - 1)⁻¹ := by field_simp; ring
  rw [he, Real.rpow_rpow_inv hy.le hp.ne'] at hQ
  refine hQ.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with t ht
  rw [← Real.rpow_mul (h.nonneg _ ht.le), mul_div_cancel₀ p hp.ne']

/-- Core differential inequality of the integral comparison. -/
theorem speed_derivative_lt {r : ℝ} (hr : 0 < r) :
    f (U r) - (m : ℝ) * (C K r / S K r) * Y r ^ (p - 1)
      < f (U r) / ((m : ℝ) + 1) := by
  have h1 := lemma_4_9 h hk hr
  have h2 := h1.1.trans_lt h1.2
  rw [(h.du r hr).deriv, abs_neg, abs_of_pos (speed_pos h hk hr)] at h2
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr h.hm
  apply radial_derivative_lt (n := (m : ℝ) + 1) (y := Y r ^ (p - 1)) (B := C K r / S K r)
    (by linarith) (Real.rpow_pos_of_pos (speed_pos h hk hr) _)
  · refine h2.trans_eq ?_
    unfold S C
    rw [Real.tanh_eq_sinh_div_cosh]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  · rw [add_sub_cancel_right]

/-- Strict radial form of Corollary 1.1. The integral is taken in the
height variable and the factor is exactly p / (n (p-1)). -/
theorem radial_integral_strict {r : ℝ} (hr : 0 < r) :
    |deriv U r| ^ p <
      p / (((m : ℝ) + 1) * (p - 1)) * ∫ s in U r..U 0, f s := by
  have hp := h.hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let A (u : ℝ) := ∫ s in u..U 0, f s
  let c := p / (((m : ℝ) + 1) * (p - 1))
  let D (t : ℝ) := c * A (U t) - Y t ^ p
  have hA : ContinuousOn A (Ioi 0) :=
    fun x hx => (potential_deriv h hx).continuousAt.continuousWithinAt
  have hD : ContinuousOn D (Ici 0) :=
    (continuousOn_const.mul (hA.comp h.cu (fun t ht => h.pos t ht))).sub
      (h.cy.rpow_const (fun _ _ => Or.inr hp0.le))
  have hmono : StrictMonoOn D (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hD
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := ht
    have hd : HasDerivAt (fun x => A (U x)) (-f (U t) * -Y t) t :=
      (potential_deriv h (h.pos t ht0.le)).comp t (h.du t ht)
    unfold D
    rw [((hd.const_mul c).fun_sub (energy_deriv h hk ht)).deriv]
    apply sub_pos.mpr
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (speed_derivative_lt h hk ht0) (div_pos hp0 hp1))
      (speed_pos h hk ht0)) ?_
    unfold c
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hx := hmono le_rfl hr.le hr
  have hzero : D 0 = 0 := by simp [D, A, h.pole, Real.zero_rpow hp0.ne']
  rw [hzero] at hx
  rw [(h.du r hr).deriv, abs_neg, abs_of_pos (speed_pos h hk hr)]
  exact sub_pos.mp hx

/-- The speed formulation includes the prescribed pole value, where the
radial equation itself is singular. -/
theorem radial_integral {r : ℝ} (hr : 0 ≤ r) :
    Y r ^ p ≤ p / (((m : ℝ) + 1) * (p - 1)) * (∫ s in U r..U 0, f s) ∧
      (Y r ^ p = p / (((m : ℝ) + 1) * (p - 1)) * (∫ s in U r..U 0, f s) ↔
        U r = U 0) := by
  rcases hr.eq_or_lt with he | ht
  · subst r
    simp [h.pole, Real.zero_rpow (zero_lt_one.trans h.hp).ne']
  · have hs := radial_integral_strict h hk ht
    rw [(h.du r ht).deriv, abs_neg, abs_of_pos (speed_pos h hk ht)] at hs
    exact ⟨hs.le, iff_of_false hs.ne ((decreasing h hk) le_rfl ht.le ht).ne⟩

end
end PLaplace.Hyperbolic
