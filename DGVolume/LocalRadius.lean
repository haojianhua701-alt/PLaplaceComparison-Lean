module

public import PLaplaceApplications

/-!
# Hyperbolic estimates before a first zero

All differential identities below hold on the positive part of an initial
branch. Bounds obtained by integrating up to a finite endpoint require
positivity only in the half-open interval preceding it.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Filter Topology PLaplace.Flux

variable {m : ℕ} {p K r : ℝ} {f U Y : ℝ → ℝ}

theorem area_mono (hk : 0 < K) : Monotone (S K) := by
  intro u v huv
  exact div_le_div_of_nonneg_right
    (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left huv hk.le)) hk.le

section Branch
variable (h : InitialBranch m p (S K) f U Y) (hk : 0 < K)
include h hk

theorem speed_pos (hr : 0 < r) (hu : ∀ t ∈ Ico 0 r, 0 < U t) : 0 < Y r :=
  h.positive_speed (fun t _ => (s_deriv hk t).continuousAt.continuousWithinAt)
    (fun _ ht => s_pos hk ht) hr hu

theorem decreasing (hu : ∀ t ∈ Ico 0 r, 0 < U t) : StrictAntiOn U (Icc 0 r) :=
  Existence.strict_decrease h (fun t _ => (s_deriv hk t).continuousAt.continuousWithinAt)
    (fun _ ht => s_pos hk ht) hu

theorem speed_power_deriv (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    HasDerivAt (fun t => Y t ^ (p - 1))
      (f (U r) - (m : ℝ) * (C K r / S K r) * Y r ^ (p - 1)) r := by
  have hs := s_pos hk hr
  have ha := (h.flux r hr hu).div (Hyperbolic.area_deriv hk h.hm hr) (pow_pos hs m).ne'
  have hb := ha.congr_of_eventuallyEq (f₁ := fun x => Y x ^ (p-1)) (by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact (mul_div_cancel_left₀ _ (pow_pos (s_pos hk hx) m).ne').symm)
  refine hb.congr_deriv ?_
  field_simp

theorem speed_deriv (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    HasDerivAt Y (f (U r) * Y r / ((p - 1) * Y r ^ (p - 1)) -
      (m : ℝ) * (C K r / S K r) / (p - 1) * Y r) r := by
  have hp := sub_pos.mpr h.hp
  have hy := speed_pos h hk hr (fun _ ht => hu _ (Ico_subset_Icc_self ht))
  have hyp := Real.rpow_pos_of_pos hy (p-1)
  have hd := (speed_power_deriv h hk hr hu).rpow_const (p := (p-1)⁻¹) (Or.inl hyp.ne')
  rw [Real.rpow_sub_one hyp.ne', Real.rpow_rpow_inv hy.le hp.ne'] at hd
  have hb := hd.congr_of_eventuallyEq (f₁ := Y) (by
    filter_upwards [lt_mem_nhds hr] with t ht
    exact (Real.rpow_rpow_inv (h.nonneg _ ht.le) hp.ne').symm)
  have hs := s_pos hk hr
  convert hb using 1
  field_simp

theorem area_speed_deriv (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    HasDerivAt (fun t => S K t * Y t)
      (S K r * f (U r) / ((p-1) * Y r ^ (p-2)) +
        (1 - (m:ℝ)/(p-1)) * C K r * Y r) r := by
  have hp := sub_pos.mpr h.hp
  have hy := speed_pos h hk hr (fun _ ht => hu _ (Ico_subset_Icc_self ht))
  have hs := s_pos hk hr
  have hyp := Real.rpow_pos_of_pos hy (p-1)
  convert (s_deriv hk r).mul (speed_deriv h hk hr hu) using 1
  rw [show p-2 = p-1-1 by ring, Real.rpow_sub_one hy.ne']
  field_simp
  ring

theorem drop_of_derivative {c : ℝ} (hr : 0 < r) (hu : ∀ t ∈ Ico 0 r, 0 < U t)
    (hbound : ∀ t ∈ Ioo 0 r, Y t ≤ c *
      (S K t * f (U t) / ((p-1) * Y t ^ (p-2)) +
        (1 - (m:ℝ)/(p-1)) * C K t * Y t)) :
    U 0 - U r ≤ c * (S K r * Y r) := by
  have hs : Continuous (S K) :=
    continuous_iff_continuousAt.mpr (fun t => (s_deriv hk t).continuousAt)
  have hsub (t : ℝ) (ht : t ∈ Ioo 0 r) : ∀ x ∈ Icc 0 t, 0 < U x :=
    fun x hx => hu x ⟨hx.1,hx.2.trans_lt ht.2⟩
  have hd (t : ℝ) (ht : t ∈ Ioo 0 r) :=
    (h.du t ht.1 (hsub t ht)).fun_add ((area_speed_deriv h hk ht.1 (hsub t ht)).const_mul c)
  have hm : MonotoneOn (fun t => U t + c * (S K t * Y t)) (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (h.cu.add (continuousOn_const.mul (hs.continuousOn.mul h.cy))).mono
        Icc_subset_Ici_self
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(hd t ht).deriv]
    linarith only [hbound t ht]
  have hh := hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  simp only [h.pole, mul_zero, add_zero] at hh
  linarith only [hh]

theorem flux_mono (hu : ∀ t ∈ Ico 0 r, 0 < U t) :
    MonotoneOn (fun t => S K t ^ m * Y t ^ (p-1)) (Icc 0 r) := by
  have hs : Continuous (S K) :=
    continuous_iff_continuousAt.mpr (fun t => (s_deriv hk t).continuousAt)
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact ((hs.pow m).continuousOn.mul
      (h.cy.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr h.hp.le)))).mono
      Icc_subset_Ici_self
  rw [interior_Icc]
  intro t ht
  rw [(h.flux t ht.1 (fun x hx => hu x ⟨hx.1,hx.2.trans_lt ht.2⟩)).deriv]
  exact mul_pos (pow_pos (s_pos hk ht.1) m) (h.fpos _ (hu t ⟨ht.1.le,ht.2⟩))

/-- Compare the flux with an explicit primitive using the final source value. -/
theorem force_upper (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    S K r * f (U r) ≤ ((m:ℝ)+1) * C K r * Y r ^ (p-1) := by
  let A := ((m:ℝ)+1) * C K r
  let F := fun t => A * (S K t ^ m * Y t ^ (p-1)) - S K t ^ (m+1) * f (U r)
  have hs : Continuous (S K) :=
    continuous_iff_continuousAt.mpr (fun t => (s_deriv hk t).continuousAt)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 r) : HasDerivAt F
      (A * (S K t ^ m * f (U t)) - ((m:ℝ)+1) * S K t ^ m * C K t * f (U r)) t := by
    have ha := (h.flux t ht.1
      (fun x hx => hu x ⟨hx.1,hx.2.trans ht.2.le⟩)).const_mul A
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using!
      ha.fun_sub (((s_deriv hk t).fun_pow (m+1)).mul_const (f (U r)))
  have hf : MonotoneOn F (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact ((continuousOn_const.mul ((hs.pow m).continuousOn.mul
        (h.cy.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr h.hp.le))))).sub
        ((hs.pow (m+1)).continuousOn.mul continuousOn_const)).mono Icc_subset_Ici_self
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    have hc : C K t ≤ C K r := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_pos (mul_pos hk ht.1),abs_of_pos (mul_pos hk hr)]
      exact mul_le_mul_of_nonneg_left ht.2.le hk.le
    have hur := hu r (right_mem_Icc.mpr hr.le)
    have hut := hu t (Ioo_subset_Icc_self ht)
    have hud := decreasing h hk (r := r) (fun _ hx => hu _ (Ico_subset_Icc_self hx))
    have hf := h.fmono hur hut
      (hud (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hr.le) ht.2).le
    have he := mul_le_mul hc hf (h.fpos _ hur).le (c_pos K r).le
    rw [(hd t ht).deriv, sub_nonneg]
    unfold A
    have hs' := s_pos hk ht.1
    linarith only [mul_le_mul_of_nonneg_left he
      (show 0 ≤ ((m:ℝ)+1) * S K t ^ m by positivity)]
  have hfr := hf (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  have hzero : F 0 = 0 := by simp [F,S,zero_pow h.hm.ne']
  rw [hzero] at hfr
  unfold F A at hfr
  rw [pow_succ] at hfr
  exact le_of_mul_le_mul_left (by linarith only [hfr]) (pow_pos (s_pos hk hr) m)

end Branch

/-- A radius estimate for a branch which need only be positive up to twice
the prescribed radius. The mean value point in the outer half controls
the speed at the middle radius by monotonicity of the flux. -/
theorem bound_radius (hp : 1 < p) (hk : 0 < K)
    (hH : Tendsto (Scale.H f p) atTop atTop) (hr : 0 < r) :
    ∃ D > 0, ∀ {U Y : ℝ → ℝ}, InitialBranch m p (S K) f U Y →
      (∀ t ∈ Icc 0 (2*r), 0 < U t) → U r ≤ D ∧ S K r * Y r ≤ D := by
  have hq := sub_pos.mpr hp
  have hr' : r < 2*r := by linarith
  have hsr := s_pos hk hr
  have hs2 := s_pos hk (hr.trans hr')
  have hc := c_pos K r
  let L := S K (2*r) ^ m / (S K r ^ m * r ^ (p-1))
  have hL : 0 < L := by unfold L; positivity
  let A := (((m:ℝ)+1) * C K r / S K r) * L
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hH.eventually (eventually_gt_atTop A))
  let D := max B 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right B 1)
  refine ⟨max D (S K r * (L * D ^ (p-1)) ^ ((p-1)⁻¹)), hD.trans_le (le_max_left _ _), ?_⟩
  intro U Y h hu
  have hu' : ∀ t ∈ Icc 0 r, 0 < U t := fun _ ht => hu _ ⟨ht.1, ht.2.trans hr'.le⟩
  have hur := hu' r (right_mem_Icc.mpr hr.le)
  have hu2 := hu (2*r) (right_mem_Icc.mpr (hr.trans hr').le)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope U (fun t => -Y t) hr'
    (h.cu.mono (fun _ ht => hr.le.trans ht.1))
    (fun t ht => h.du t (hr.trans ht.1) (fun _ hq => hu _ ⟨hq.1,hq.2.trans ht.2.le⟩))
  have hyx : Y x ≤ U r / r := by
    rw [show 2*r-r = r by ring] at he
    rw [eq_div_iff hr.ne'] at he
    apply (le_div_iff₀ hr).mpr
    linarith
  have hm := flux_mono h hk (r := 2*r) (fun _ ht => hu _ (Ico_subset_Icc_self ht))
  have hxp := hr.trans hx.1
  have hflux := hm ⟨hr.le,hr'.le⟩ ⟨hxp.le,hx.2.le⟩ hx.1.le
  have hy : Y r ^ (p-1) ≤ L * U r ^ (p-1) := by
    apply le_of_mul_le_mul_left _ (pow_pos hsr m)
    calc
      _ ≤ _ := hflux
      _ ≤ S K (2*r) ^ m * (U r / r) ^ (p-1) :=
        mul_le_mul (pow_le_pow_left₀ (s_pos hk hxp).le (area_mono hk hx.2.le) _)
          (Real.rpow_le_rpow (h.nonneg x hxp.le) hyx hq.le)
          (Real.rpow_nonneg (h.nonneg x hxp.le) _) (pow_nonneg hs2.le _)
      _ = _ := by
        rw [Real.div_rpow hur.le hr.le]
        unfold L
        field_simp
  have hratio : Scale.H f p (U r) ≤ A := by
    unfold Scale.H A
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hur _)).mpr
    rw [mul_assoc]
    have hf : f (U r) ≤ ((m:ℝ)+1) * C K r / S K r * Y r ^ (p-1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsr, mul_comm (f (U r))]
      exact force_upper h hk hr hu'
    exact hf.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hub : U r ≤ D :=
    (lt_of_not_ge (fun hge => (not_lt_of_ge hratio) (hB _ hge))).le.trans (le_max_left _ _)
  refine ⟨hub.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  apply mul_le_mul_of_nonneg_left _ hsr.le
  have hyy := hy.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hur.le hub hq.le) hL.le)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (h.nonneg r hr.le) _) hyy
    (inv_nonneg.mpr hq.le)
  rwa [Real.rpow_rpow_inv (h.nonneg r hr.le) hq.ne'] at hpow

end PLaplace.Phase.Slide
end
