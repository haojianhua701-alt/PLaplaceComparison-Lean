module

public import PLaplaceComparison.FirstZero
public import PLaplaceComparison.Hyperbolic

@[expose] public section


/-!
# Riccati equation and the constant barrier in Lemma 4.2

The initial branch may have a finite first zero. We work on its positive
interval and deduce global positivity from a bound on the normalized source.
-/

namespace PLaplace.Riccati
open Set Filter Topology PLaplace.Flux

noncomputable section

variable {m : ℕ} {p K r : ℝ} {f U Y : ℝ → ℝ}

/-- A continuous function cannot first reach a level from below at a
point where it has strictly negative derivative. -/
private theorem no_upcross {g : ℝ → ℝ} {A R : ℝ}
    (hR : 0 ≤ R) (hc : ContinuousOn g (Icc 0 R)) (h0 : g 0 < A)
    (hd : ∀ t ∈ Ioc 0 R, g t = A → ∃ d < 0, HasDerivAt g d t) :
    g R < A := by
  by_contra! hge
  let T := g ⁻¹' ({A} : Set ℝ) ∩ Icc 0 R
  have hT : IsClosed T := by
    obtain ⟨s, hs, he⟩ := continuousOn_iff_isClosed.mp hc {A} isClosed_singleton
    unfold T
    rw [he]
    exact hs.inter isClosed_Icc
  have exists_le (t : ℝ) (ht : t ∈ Icc 0 R) (hgt : A ≤ g t) : ∃ x ∈ T, x ≤ t := by
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc ht.1
      (hc.mono (Icc_subset_Icc_right ht.2)) (show A ∈ Icc (g 0) (g t) from ⟨h0.le,hgt⟩)
    exact ⟨x, ⟨he, hx.1, hx.2.trans ht.2⟩, hx.2⟩
  obtain ⟨x, hx, _⟩ := exists_le R (right_mem_Icc.mpr hR) hge
  have hm := hT.isLeast_csInf ⟨x,hx⟩ ⟨0, fun _ hy => hy.2.1⟩
  have he : g (sInf T) = A := hm.1.1
  have ht : 0 < sInf T := lt_of_le_of_ne hm.1.2.1 (fun hh => h0.ne (hh ▸ he))
  obtain ⟨d, hd', hdg⟩ := hd _ ⟨ht,hm.1.2.2⟩ he
  have hlim := (hasDerivWithinAt_iff_tendsto_slope'
    (show sInf T ∉ Iio (sInf T) from lt_irrefl (sInf T))).mp hdg.hasDerivWithinAt
  apply not_le.mpr hd'
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT ht] with t hti
  have hlt : g t < A := by
    by_contra! hgt
    obtain ⟨y, hy, hyt⟩ := exists_le t ⟨hti.1.le, hti.2.le.trans hm.1.2.2⟩ hgt
    exact (not_le.mpr hti.2) ((hm.2 hy).trans hyt)
  rw [slope_def_field, he]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr hti.2.le)

variable (h : InitialBranch m p (S K) f U Y) (hk : 0 < K)
include h hk

private theorem speed_power (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    HasDerivAt (fun t => Y t ^ (p - 1))
      (f (U r) - (m:ℝ) * (C K r / S K r) * Y r ^ (p-1)) r := by
  have hs := s_pos hk hr
  have a := (h.flux r hr hu).div (Hyperbolic.area_deriv hk h.hm hr) (pow_pos hs m).ne'
  have b := a.congr_of_eventuallyEq
    (f₁ := fun t => Y t ^ (p - 1)) (by
      filter_upwards [lt_mem_nhds hr] with t ht
      exact (mul_div_cancel_left₀ _ (pow_pos (s_pos hk ht) m).ne').symm)
  convert b using 1
  field_simp


/-- The Riccati identity on every positive initial segment, with z = Y/U. -/
theorem equation (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    HasDerivAt (fun t => (Y t / U t) ^ (p-1))
      (f (U r) / U r ^ (p-1) + (p-1) * (Y r / U r)^p -
        (m:ℝ) * (C K r / S K r) * (Y r / U r) ^ (p-1)) r := by
  have hur := hu r (right_mem_Icc.mpr hr.le)
  have hy := h.positive_speed
    (fun t _ => (s_deriv hk t).continuousAt.continuousWithinAt)
    (fun _ ht => s_pos hk ht) hr (fun _ ht => hu _ (Ico_subset_Icc_self ht))
  have hp := Real.rpow_pos_of_pos hur (p-1)
  have hd := (speed_power h hk hr hu).div
    ((h.du r hr hu).rpow_const (p := p-1) (Or.inl hur.ne')) hp.ne'
  have he := hd.congr_of_eventuallyEq
    (f₁ := fun t => (Y t / U t) ^ (p-1)) (by
      filter_upwards [lt_mem_nhds hr, (h.du r hr hu).continuousAt.eventually
        (lt_mem_nhds hur)] with t ht ht'
      exact Real.div_rpow (h.nonneg t (le_of_lt ht)) (le_of_lt ht') _)
  have hz : (Y r / U r)^p = (Y r / U r)^(p-1) * (Y r / U r) := by
    rw [← Real.rpow_add_one (div_pos hy hur).ne', sub_add_cancel]
  convert he using 1
  rw [hz, Real.div_rpow hy.le hur.le, Real.rpow_sub_one hur.ne' (p-1)]
  generalize C K r / S K r = B
  field_simp
  ring

omit h hk in
theorem radial_equation (h : Radial m p (S K) f U Y) (hk : 0 < K) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => (Y t / U t) ^ (p-1))
      (f (U r) / U r ^ (p-1) + (p-1) * (Y r / U r)^p -
        (m:ℝ) * (C K r / S K r) * (Y r / U r) ^ (p-1)) r := by
  have hb : InitialBranch m p (S K) f U Y :=
    ⟨h.hm,h.hp,h.pos 0 le_rfl,h.nonneg,h.pole,h.cu,h.cy,
      fun t ht _ => h.du t ht, fun t ht _ => h.flux t ht,h.fpos,h.fmono,h.fc⟩
  exact equation hb hk hr (fun _ ht => h.pos _ ht.1)

omit hk in
theorem initial : Y 0 / U 0 = 0 := by rw [h.pole, zero_div]

omit hk in
private theorem value_le_initial (hr : 0 ≤ r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    U r ≤ U 0 := by
  have ha : AntitoneOn U (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (h.cu.mono Icc_subset_Ici_self)
    · rw [interior_Icc]
      exact fun t ht => (h.du t ht.1 (fun _ hx =>
        hu _ (Icc_subset_Icc_right ht.2.le hx))).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(h.du t ht.1 (fun _ hx => hu _ (Icc_subset_Icc_right ht.2.le hx))).deriv]
    exact neg_nonpos.mpr (h.nonneg _ ht.1.le)
  exact ha (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr

omit h in
private theorem shape_strict (hr : 0 < r) : K < C K r / S K r := by
  apply (lt_div_iff₀ (s_pos hk hr)).mpr
  unfold S C
  rw [mul_div_cancel₀ _ hk.ne']
  exact Real.sinh_lt_cosh _

/-- A is the constant barrier m K / p. The curvature term makes contact
strictly impossible even if the bound on the source is attained. -/
theorem below_constant
    (hf : ∀ s ∈ Ioc 0 (U 0), f s / s^(p-1) ≤ ((m:ℝ)*K/p)^p)
    (hr : 0 ≤ r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) : Y r / U r < (m:ℝ)*K/p := by
  let a := (m:ℝ)*K/p
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.hm
  have hp := zero_lt_one.trans h.hp
  have ha : 0 < a := div_pos (mul_pos hm hk) hp
  have hp1 := sub_pos.mpr h.hp
  have h0 : (Y 0 / U 0)^(p-1) < a^(p-1) := by
    rw [initial h, Real.zero_rpow hp1.ne']
    exact Real.rpow_pos_of_pos ha _
  have hc : ContinuousOn (fun t => (Y t / U t)^(p-1)) (Icc 0 r) :=
    ((h.cy.mono Icc_subset_Ici_self).div (h.cu.mono Icc_subset_Ici_self)
      (fun t ht => (hu _ ht).ne')).rpow_const (fun _ _ => Or.inr hp1.le)
  apply (Real.rpow_lt_rpow_iff (div_nonneg (h.nonneg _ hr)
    (hu _ (right_mem_Icc.mpr hr)).le) ha.le hp1).mp
  apply no_upcross hr hc h0
  intro t ht he
  have hut : ∀ x ∈ Icc 0 t, 0 < U x := fun _ hx => hu _ (Icc_subset_Icc_right ht.2 hx)
  have hpU := hut _ (right_mem_Icc.mpr ht.1.le)
  have hz : Y t / U t = a :=
    (Real.rpow_left_inj (div_nonneg (h.nonneg t ht.1.le) hpU.le) ha.le hp1.ne').mp he
  refine ⟨_, ?_, equation h hk ht.1 hut⟩
  rw [hz]
  have hbound : f (U t) / U t^(p-1) ≤ a^p :=
    hf _ ⟨hpU, value_le_initial h ht.1.le hut⟩
  have hshape : p * a^p < (m:ℝ) * (C K t / S K t) * a^(p-1) := by
    have heq : p * a^p = (m:ℝ) * K * a^(p-1) := by
      rw [Real.rpow_sub_one ha.ne']
      field_simp
      unfold a
      field_simp

    rw [heq]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (shape_strict hk ht.1) hm)
      (Real.rpow_pos_of_pos ha _)
  linarith only [hbound, hshape]

/-- The constant barrier excludes a finite first zero. -/
theorem entire_of_bound
    (hf : ∀ s ∈ Ioc 0 (U 0), f s / s^(p-1) ≤ ((m:ℝ)*K/p)^p) :
    Radial m p (S K) f U Y := by
  rcases h.alternative (fun t _ => (s_deriv hk t).continuousAt.continuousWithinAt)
      (fun _ ht => s_pos hk ht) with hrad | ⟨R, hR, hzero, hu, hy, _⟩
  · exact hrad
  have hle : Y R ≤ ((m:ℝ)*K/p) * U R := by
    have hY := (h.cy.continuousAt (Ici_mem_nhds hR)).tendsto
    have hU := (h.cu.continuousAt (Ici_mem_nhds hR)).tendsto
    apply le_of_tendsto_of_tendsto (hY.mono_left (nhdsWithin_le_nhds (s := Iio R)))
      ((tendsto_const_nhds.mul hU).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT hR] with t ht
    exact ((div_lt_iff₀ (hu t ⟨ht.1.le,ht.2⟩)).mp
      (below_constant h hk hf ht.1.le
        (fun _ hx => hu _ ⟨hx.1, hx.2.trans_lt ht.2⟩))).le
  rw [hzero, mul_zero] at hle
  exact ((not_le.mpr hy) hle).elim

/-- The full constant-barrier estimate, including the endpoint t = 0. -/
theorem constant_barrier
    (hf : ∀ s ∈ Ioc 0 (U 0), f s / s^(p-1) ≤ ((m:ℝ)*K/p)^p) :
    Radial m p (S K) f U Y ∧ ∀ t ≥ 0,
      Y t / U t < (m:ℝ)*K/p ∧ U 0 * Real.exp (-((m:ℝ)*K/p) * t) ≤ U t := by
  have he := entire_of_bound h hk hf
  let a := (m:ℝ)*K/p
  have hz (t : ℝ) (ht : 0 ≤ t) : Y t / U t < a :=
    below_constant h hk hf ht (fun _ hx => he.pos _ hx.1)
  have dd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x => U x * Real.exp (a*x))
        ((-Y t + a * U t) * Real.exp (a*t)) t := by
    convert (he.du t ht).mul (((hasDerivAt_id' t).const_mul a).exp) using 1
    ring
  have hm : StrictMonoOn (fun x => U x * Real.exp (a*x)) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact h.cu.mul (Real.continuous_exp.comp
        ((continuous_const (y := a)).mul continuous_id)).continuousOn
    rw [interior_Ici]
    intro t ht
    rw [(dd t ht).deriv]
    apply mul_pos _ (Real.exp_pos _)
    rw [neg_add_eq_sub]
    exact sub_pos.mpr ((div_lt_iff₀ (he.pos _ (Ioi_subset_Ici_self ht))).mp
      (hz t (Ioi_subset_Ici_self ht)))
  refine ⟨he, fun t ht => ⟨hz t ht, ?_⟩⟩
  have hb := hm.monotoneOn le_rfl ht ht
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  simpa only [mul_zero, Real.exp_zero, mul_one] using hb

omit h in
/-- If the source limit is strictly below the threshold then a single
upper bound on the initial height works for every branch.
No global existence is built into the definition of an initial branch. -/
theorem small_initial_values {L : ℝ}
    (hlim : Tendsto (fun s => f s / s^(p-1)) (𝓝[>] 0) (𝓝 L))
    (hL : L < ((m:ℝ)*K/p)^p) :
    ∃ ε > 0, ∀ U Y : ℝ → ℝ, InitialBranch m p (S K) f U Y → U 0 < ε →
      Radial m p (S K) f U Y ∧ ∀ t ≥ 0,
        Y t / U t < (m:ℝ)*K/p ∧ U 0 * Real.exp (-((m:ℝ)*K/p) * t) ≤ U t := by
  obtain ⟨ε, hε, hε'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hlim.eventually (gt_mem_nhds hL))
  refine ⟨ε, hε, fun U Y h hsmall => constant_barrier h hk ?_⟩
  intro s hs
  exact le_of_lt (hε' ⟨hs.1, hs.2.trans_lt hsmall⟩)

end
end PLaplace.Riccati
