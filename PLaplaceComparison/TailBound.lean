module

public import PLaplaceComparison.Hyperbolic
public import PLaplaceComparison.Riccati

@[expose] public section


/-!
# Estimates at infinity for a positive radial solution

The comparison of Y with a fixed multiple of U uses the sign of f and
the monotonicity of the radial shape operator. It gives a bound for
the logarithmic slope without first assuming any asymptotic behavior.
-/

namespace PLaplace.Hyperbolic

open Set Filter Topology Flux
noncomputable section

variable {m : ℕ} {p K : ℝ} {f U Y : ℝ → ℝ}
  (h : Radial m p (S K) f U Y) (hk : 0 < K)

include h hk

theorem speed_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt Y (f (U r) * Y r / ((p - 1) * Y r ^ (p - 1)) -
      (m : ℝ) * (C K r / S K r) / (p - 1) * Y r) r := by
  have hp := sub_pos.mpr h.hp
  have hy := speed_pos h hk hr
  have hyp := Real.rpow_pos_of_pos hy (p-1)
  have hd := (speed_power_deriv h hk hr).rpow_const (p := (p-1)⁻¹) (Or.inl hyp.ne')
  rw [Real.rpow_sub_one hyp.ne', Real.rpow_rpow_inv hy.le hp.ne'] at hd
  have hb := hd.congr_of_eventuallyEq (f₁ := Y) (by
    filter_upwards [lt_mem_nhds hr] with t ht
    exact (Real.rpow_rpow_inv (h.nonneg _ ht.le) hp.ne').symm)
  have hs := s_pos hk hr
  convert hb using 1
  field_simp


omit hk in
theorem no_tail_speed_lower {c s : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ¬ ∀ t ≥ s, c ≤ Y t := by
  intro hlow
  let b := s + U s / c
  have hb : s < b := lt_add_of_pos_right _ (div_pos (h.pos s hs.le) hc)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope U (fun t => -Y t) hb
    (h.cu.mono (fun _ hy => hs.le.trans hy.1))
    (fun t ht => h.du t (hs.trans ht.1))
  have hi : (U b - U s) / (b - s) ≤ -c := by
    rw [← he]
    exact neg_le_neg (hlow x hx.1.le)
  have heq : -c * (b - s) = -U s := by
    unfold b
    rw [add_sub_cancel_left, neg_mul, mul_div_cancel₀ _ hc.ne']
  linarith [(div_le_iff₀ (sub_pos.mpr hb)).mp hi, h.pos b (hs.trans hb).le]

/-- A global, pointwise estimate for the logarithmic gradient of every entire
positive branch. No extremality of the initial value is needed. -/
theorem log_gradient_bound {r : ℝ} (hr : 0 < r) :
    Y r / U r < (m : ℝ) * (C K r / S K r) / (p - 1) := by
  let L := (m : ℝ) * (C K r / S K r) / (p - 1)
  have hp := sub_pos.mpr h.hp
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr h.hm
  have hL : 0 < L := div_pos (mul_pos hm (div_pos (c_pos _ _) (s_pos hk hr))) hp
  let G (x : ℝ) := Y x - L * U x
  have hinc : StrictMonoOn G (Ici r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact (h.cy.sub (continuousOn_const.mul h.cu)).mono (Ici_subset_Ici.mpr hr.le)
    intro t ht
    have hrt : r ≤ t := interior_subset ht
    have ht' := hr.trans_le hrt
    have hy := speed_pos h hk ht'
    have hLt : (m : ℝ) * (C K t / S K t) / (p - 1) ≤ L :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((shape_decreasing hk).antitoneOn hr ht' hrt) hm.le) hp.le
    have hf := div_pos (mul_pos (h.fpos _ (h.pos t ht'.le)) hy)
      (mul_pos hp (Real.rpow_pos_of_pos hy (p - 1)))
    unfold G
    rw [((speed_deriv h hk ht').fun_sub ((h.du t ht').const_mul L)).deriv]
    linarith only [hf, mul_le_mul_of_nonneg_right hLt hy.le]
  rw [div_lt_iff₀ (h.pos r hr.le)]
  by_contra! hbad
  have hg : 0 ≤ G r := sub_nonneg.mpr hbad
  have hs : r < r + 1 := lt_add_one _
  have hc := hg.trans_lt (hinc le_rfl hs.le hs)
  apply no_tail_speed_lower h (hr.trans hs) hc
  intro t ht
  have hst := hs.le.trans ht
  exact (hinc.monotoneOn hs.le hst ht).trans
    (sub_le_self _ (mul_pos hL (h.pos t (hr.le.trans hst))).le)

omit h in
theorem shape_limit : Tendsto (fun t => C K t / S K t) atTop (𝓝 K) := by
  have he : Tendsto (fun t => Real.exp (-(K*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
  have hf : Tendsto (fun t => Real.exp (-(K*t)) / S K 1) atTop (𝓝 0) := by
    simpa only [zero_div] using he.div_const (S K 1)
  have hg : Tendsto (fun t => Real.exp (-(K*t)) / S K t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hf ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (div_pos (Real.exp_pos _) (s_pos hk ht)).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (s_pos hk zero_lt_one)
        (div_le_div_of_nonneg_right
          (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left ht hk.le)) hk.le)
  have hh := hg.const_add K
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs := s_pos hk ht
  rw [eq_div_iff hs.ne', add_mul, div_mul_cancel₀ _ hs.ne']
  unfold S C
  rw [mul_div_cancel₀ _ hk.ne', Real.cosh_eq, Real.sinh_eq]
  ring

theorem eventual_log_gradient_lt {c : ℝ} (hc : (m : ℝ) * K / (p - 1) < c) :
    ∀ᶠ t in atTop, Y t / U t < c := by
  have ha := ((shape_limit hk).const_mul (m : ℝ)).div_const (p - 1)
  filter_upwards [eventually_gt_atTop (0 : ℝ), ha.eventually (gt_mem_nhds hc)] with t ht he
  exact (log_gradient_bound h hk ht).trans he

omit h hk in
/-- A bounded continuous function cannot have its derivative uniformly
positive everywhere above a level which it has already reached. -/
theorem barrier_at_infinity {W : ℝ → ℝ} {a B δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn W (Ici a)) (hb : ∀ t ≥ a, W t ≤ B)
    (hd : ∀ t ≥ a, W a ≤ W t → ∃ d > δ, HasDerivAt W d t) : False := by
  let b := a + ((B - W a) / δ + 1)
  have hab : a < b := lt_add_of_pos_right _
    (add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr (hb a le_rfl)) hδ.le) zero_lt_one)
  let G (t : ℝ) := W t - δ * (t - a)
  have hG : ContinuousOn G (Icc a b) :=
    (hc.mono Icc_subset_Ici_self).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hG
  have hge : W a ≤ W x - δ * (x - a) := by
    have he : G a ≤ G x := hmax (left_mem_Icc.mpr hab.le)
    simpa only [G, sub_self, mul_zero, sub_zero] using he
  have hxb : x < b := by
    contrapose! hge
    have he : x = b := le_antisymm hx.2 hge
    rw [he, show b - a = (B - W a) / δ + 1 from add_sub_cancel_left _ _,
      mul_add, mul_div_cancel₀ _ hδ.ne', mul_one]
    linarith [hb b hab.le]
  obtain ⟨d, hdδ, hw⟩ := hd x hx.1 (hge.trans (sub_le_self _
    (mul_nonneg hδ.le (sub_nonneg.mpr hx.1))))
  have hg : HasDerivAt G (d - δ) x := by
    simpa only [mul_one] using hw.fun_sub (((hasDerivAt_id' x).sub_const a).const_mul δ)
  have hlim := (hasDerivWithinAt_iff_tendsto_slope'
    (show x ∉ Ioi x from lt_irrefl x)).mp hg.hasDerivWithinAt
  have hi : ∀ᶠ t in 𝓝[>] x, 0 < slope G x t :=
    hlim.eventually (lt_mem_nhds (sub_pos.mpr hdδ))
  obtain ⟨t, ht, hs⟩ := ((show ∀ᶠ t in 𝓝[>] x, t ∈ Ioc x b from Ioc_mem_nhdsGT hxb).and hi).exists
  rw [slope_def_field] at hs
  have hh : G t ≤ G x := hmax (show t ∈ Icc a b from ⟨hx.1.trans ht.1.le, ht.2⟩)
  exact (not_le_of_gt hs) (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hh) (sub_nonneg.mpr ht.1.le))

omit h hk in
/-- Uniform positivity of the limiting polynomial above its largest
nonnegative zero on a bounded interval with right endpoint larger than
m K / (p - 1). -/
theorem polynomial_gap {l α c B : ℝ} (hp₀ : 1 < p) (hl : 0 ≤ l)
    (hα : IsGreatest {x : ℝ | 0 ≤ x ∧ l + (p-1) * x ^ p -
      (m : ℝ) * K * x ^ (p-1) = 0} α) (hc : α < c)
    (hB : (m : ℝ) * K / (p-1) < B) (hcb : c ≤ B) :
    ∃ δ > 0, ∀ x ∈ Icc c B, 3 * δ ≤ l + (p-1) * x ^ p -
      (m : ℝ) * K * x ^ (p-1) := by
  let P (x : ℝ) := l + (p-1) * x ^ p - (m : ℝ) * K * x ^ (p-1)
  have hp := sub_pos.mpr hp₀
  have hp' := zero_lt_one.trans hp₀
  have hc' := hα.1.1.trans_lt hc
  have hb := hc'.trans_le hcb
  have hP : Continuous P :=
    (continuous_const.add (continuous_const.mul
      (continuous_id.rpow_const (fun _ => Or.inr hp'.le)))).sub
        (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hp.le)))
  have he : 0 < P B := by
    have hi := mul_pos (sub_pos.mpr ((div_lt_iff₀ hp).mp hB))
      (Real.rpow_pos_of_pos hb (p-1))
    have hpow : B ^ p = B ^ (p-1) * B := by
      rw [← Real.rpow_add_one hb.ne', sub_add_cancel]
    unfold P
    rw [hpow]
    linarith only [hl, hi]
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcb)
    hP.continuousOn
  have hpx : 0 < P x := by
    by_contra! hle
    obtain ⟨y,hy,hpy⟩ := intermediate_value_Icc hx.2 hP.continuousOn
      (show (0 : ℝ) ∈ Icc (P x) (P B) from ⟨hle, he.le⟩)
    have hay := hc.trans_le (hx.1.trans hy.1)
    exact (not_le_of_gt hay) (hα.2 (show y ∈ {z : ℝ | 0 ≤ z ∧ P z = 0} from
      ⟨hα.1.1.trans hay.le,hpy⟩))
  refine ⟨P x / 3, by positivity, fun y hy => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  exact hmin hy

/-- Upper asymptotic estimate in Proposition 4.10. It holds for every
positive branch. The hypothesis on α merely specifies the largest root. -/
theorem upper_at_infinity {l α : ℝ}
    (hl : 0 ≤ l) (hlim : Tendsto (fun s => f s / s ^ (p-1)) (𝓝[>] 0) (𝓝 l))
    (hα : IsGreatest {x : ℝ | 0 ≤ x ∧ l + (p-1) * x ^ p -
      (m : ℝ) * K * x ^ (p-1) = 0} α)
    {c : ℝ} (hc : α < c) : ∀ᶠ t in atTop, Y t / U t < c := by
  let z (t : ℝ) := Y t / U t
  let W (t : ℝ) := z t ^ (p-1)
  let B := max c ((m : ℝ) * K / (p-1)) + 1
  have hcb : c ≤ B := (le_max_left _ _).trans (lt_add_one _).le
  have hB : (m : ℝ) * K / (p-1) < B := (le_max_right _ _).trans_lt (lt_add_one _)
  have hb := (hα.1.1.trans_lt hc).trans_le hcb
  have hp := sub_pos.mpr h.hp
  obtain ⟨δ,hδ,hgap⟩ := polynomial_gap h.hp hl hα hc hB hcb
  have hu : Tendsto U atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_zero h hk, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact h.pos _ ht
  have hH : ∀ᶠ t in atTop, l - δ < f (U t) / U t ^ (p-1) :=
    (hlim.comp hu).eventually (lt_mem_nhds (sub_lt_self _ hδ))
  have hBp := Real.rpow_pos_of_pos hb (p-1)
  have hM : ∀ᶠ t in atTop, (m : ℝ) * (C K t / S K t) < (m : ℝ) * K + δ / B ^ (p-1) :=
    ((shape_limit hk).const_mul (m : ℝ)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (div_pos hδ hBp)))
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and
    ((eventual_log_gradient_lt h hk hB).and (hH.and hM)))
  filter_upwards [eventually_ge_atTop a] with t ht
  by_contra! hlarge
  have hbound (x : ℝ) (hx : t ≤ x) : W x ≤ B ^ (p-1) := by
    obtain ⟨hx', hxb, _⟩ := ha x (ht.trans hx)
    exact Real.rpow_le_rpow (div_pos (speed_pos h hk hx') (h.pos _ hx'.le)).le hxb.le hp.le
  have hw : ContinuousOn W (Ici t) :=
    fun x hx => (Riccati.radial_equation h hk (ha x (ht.trans hx)).1).continuousAt.continuousWithinAt
  apply barrier_at_infinity hδ hw hbound
  intro x hx hxt
  obtain ⟨hx',hxb,hHx,hMx⟩ := ha x (ht.trans hx)
  have hxp : 0 < z x := div_pos (speed_pos h hk hx') (h.pos _ hx'.le)
  have htp : 0 < z t := div_pos (speed_pos h hk (ha t ht).1) (h.pos _ (ha t ht).1.le)
  have hcx : c ≤ z x :=
    hlarge.trans ((Real.rpow_le_rpow_iff htp.le hxp.le hp).mp hxt)
  have hg := hgap (z x) ⟨hcx,hxb.le⟩
  have hdiff : ((m : ℝ) * (C K x / S K x) - (m : ℝ) * K) * z x ^ (p-1) ≤ δ := by
    have he : (m : ℝ) * (C K x / S K x) - (m : ℝ) * K ≤ δ / B ^ (p-1) := by
      linarith only [hMx]
    exact (mul_le_mul he (hbound x hx) (Real.rpow_pos_of_pos hxp _).le
      (div_pos hδ hBp).le).trans_eq (div_mul_cancel₀ _ hBp.ne')
  refine ⟨_, ?_, Riccati.radial_equation h hk hx'⟩
  unfold z at hg hdiff
  linarith only [hg, hHx, hdiff]

end
end PLaplace.Hyperbolic
