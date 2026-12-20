module

public import PLaplaceComparison.Hyperbolic
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section


/-!
# A radial phase equation with a one-sided derivative at the pole

In Lemma 4.8 the dimension is m+1. We use the flux divided by S^(m+1)
to calculate the endpoint directly, without a Taylor expansion.
-/

namespace PLaplace.Phase
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic
noncomputable section

variable {m : ℕ} {p K : ℝ} {f U Y : ℝ → ℝ}

/-- The inverse is only used at heights in (0, U(0)]. -/
def radius (U : ℝ → ℝ) := invFunOn U (Ici 0)

/-- The p-th power of the radial speed as a function of height. -/
def P (U Y : ℝ → ℝ) (p s : ℝ) := Y (radius U s) ^ p

private def M (K t : ℝ) := C K t / S K t

private def D (m : ℕ) (p K : ℝ) (f U Y : ℝ → ℝ) (s : ℝ) :=
  p / (p-1) * (m * M K (radius U s) * Y (radius U s) ^ (p-1) - f s)

/-- The first flux asymptotic from the radial ODE and the initial conditions. -/
theorem speed_asymptotic (h : Radial m p (S K) f U Y) (hk : 0 < K) :
    Tendsto (fun r => Y r ^ (p - 1) / S K r) (𝓝[>] 0)
      (𝓝 (f (U 0) / ((m:ℝ)+1))) := by
  have hc : ContinuousOn (S K) (Ici 0) :=
    fun x _ => (s_deriv hk x).continuousAt.continuousWithinAt
  have hz : ContinuousOn (fun x => S K x ^ m * Y x ^ (p - 1)) (Ici 0) :=
    (hc.pow m).mul (h.cy.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr h.hp.le)))
  have hu : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) :=
    ((h.cu 0 le_rfl).mono Ioi_subset_Ici_self).tendsto
  have hf := (h.fc.continuousAt (isOpen_Ioi.mem_nhds (h.pos 0 le_rfl))).tendsto.comp hu
  have hC : Tendsto (C K) (𝓝[>] 0) (𝓝 1) := by
    simpa [C] using ((c_deriv hk 0).continuousAt.continuousWithinAt
      (s := Ioi 0)).tendsto
  have lim : Tendsto (fun x => S K x ^ m * f (U x) /
      (((m:ℝ)+1) * S K x ^ m * C K x)) (𝓝[>] 0) (𝓝 (f (U 0) / ((m:ℝ)+1))) := by
    have hlim := hf.div (tendsto_const_nhds (x := (m:ℝ)+1) |>.mul hC)
      (by positivity : ((m:ℝ)+1)*1 ≠ 0)
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hs := s_pos hk hx
    have hco := c_pos K x
    change f (U x) / (((m:ℝ)+1) * C K x) = _
    field_simp
  have l := HasDerivAt.lhopital_zero_right_on_Ico (f := fun x => S K x ^ m * Y x ^ (p-1))
    (f' := fun x => S K x ^ m * f (U x)) (g := fun x => S K x ^ (m+1))
    (g' := fun x => ((m:ℝ)+1) * S K x ^ m * C K x)
    zero_lt_one (fun x hx => h.flux x hx.1) (fun x _ => by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        using! (s_deriv hk x).fun_pow (m+1))
    (hz.mono Ico_subset_Ici_self) ((hc.pow _).mono Ico_subset_Ici_self)
    (fun x hx => by
      have hs := s_pos hk hx.1
      have hco := c_pos K x
      positivity)
    (by simp [S, zero_pow h.hm.ne']) (by simp [S]) lim
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hs := s_pos hk hx
  rw [pow_succ]
  field_simp

private theorem M_deriv (hk : 0 < K) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (M K) (K^2 - M K r ^ 2) r := by
  have hs := s_pos hk hr
  refine ((c_deriv hk r).fun_div (s_deriv hk r) hs.ne').congr_deriv ?_
  unfold M
  field_simp

private theorem radius_right {s : ℝ} (hs : s ∈ Ioc 0 (U 0))
    (hc : ContinuousOn U (Ici 0)) (hl : Tendsto U atTop (𝓝 0)) :
    0 ≤ radius U s ∧ U (radius U s) = s := by
  obtain ⟨r, hr, hlr⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hl.eventually (gt_mem_nhds hs.1))).exists
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hr (hc.mono Icc_subset_Ici_self)
    (show s ∈ Icc (U r) (U 0) from ⟨hlr.le, hs.2⟩)
  have hi : ∃ t ∈ Ici (0:ℝ), U t = s := ⟨t, ht.1, he⟩
  exact invFunOn_pos hi

private theorem radius_zero (hd : StrictAntiOn U (Ici 0)) :
    radius U (U 0) = 0 :=
  hd.injOn (invFunOn_apply_mem le_rfl) le_rfl
    (invFunOn_apply_eq le_rfl)

private theorem radius_pos {s : ℝ} (hs : s ∈ Ioo 0 (U 0))
    (hc : ContinuousOn U (Ici 0)) (hl : Tendsto U atTop (𝓝 0)) :
    0 < radius U s := by
  obtain ⟨hn, he⟩ := radius_right (Ioo_subset_Ioc_self hs) hc hl
  exact lt_of_le_of_ne hn (fun h => hs.2.ne (by rw [← h] at he; exact he.symm))

private theorem radius_cont (hc : ContinuousOn U (Ici 0)) (hd : StrictAntiOn U (Ici 0))
    (hl : Tendsto U atTop (𝓝 0)) : ContinuousOn (radius U) (Ioc 0 (U 0)) := by
  intro s hs
  obtain ⟨hr, he⟩ := radius_right hs hc hl
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hneg : a < 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hneg.trans_le (radius_right ht hc hl).1
    have hsa : s < U a := by simpa [he] using hd (le_of_not_gt hneg) hr ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsa)] with t ht hta
    obtain ⟨hrt, het⟩ := radius_right ht hc hl
    by_contra! hle
    have := hd.antitoneOn hrt (le_of_not_gt hneg) hle
    rw [het] at this
    exact (not_le_of_gt hta) this
  · intro a ha
    have ha0 := (hr.trans ha.le)
    have has : U a < s := by simpa [he] using hd hr ha0 ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds has)] with t ht hat
    obtain ⟨hrt, het⟩ := radius_right ht hc hl
    by_contra! hle
    have := hd.antitoneOn ha0 hrt hle
    rw [het] at this
    exact (not_le_of_gt hat) this

private theorem radius_deriv (h : Radial m p (S K) f U Y)
    (hd : StrictAntiOn U (Ici 0)) (hl : Tendsto U atTop (𝓝 0))
    (hy : ∀ r > 0, 0 < Y r) {s : ℝ} (hs : s ∈ Ioo 0 (U 0)) :
    HasDerivAt (radius U) (-Y (radius U s))⁻¹ s := by
  have hpos := radius_pos hs h.cu hl
  apply HasDerivAt.of_local_left_inverse
    ((radius_cont h.cu hd hl).continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hs)
      Ioo_subset_Ioc_self))
    (h.du _ hpos) (neg_ne_zero.mpr (hy _ hpos).ne')
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact (radius_right (Ioo_subset_Ioc_self ht) h.cu hl).2

variable (h : Radial m p (S K) f U Y) (hk : 0 < K)
include h hk

private theorem P_first
    {s : ℝ} (hs : s ∈ Ioo 0 (U 0)) :
    HasDerivAt (P U Y p) (D m p K f U Y s) s := by
  have hd := decreasing h hk
  have hl := Hyperbolic.tendsto_zero h hk
  have hy : ∀ r > 0, 0 < Y r := fun _ hr => speed_pos h hk hr
  have hp := sub_pos.mpr h.hp
  have hr := radius_pos hs h.cu hl
  have hy' := hy _ hr
  have hyz := Real.rpow_pos_of_pos hy' (p-1)
  have dr := radius_deriv h hd hl hy hs
  have dz := (speed_power_deriv h hk hr).rpow_const (p := p/(p-1)) (Or.inl hyz.ne')
  have H := dz.comp s dr
  have Hexp : (Y (radius U s) ^ (p-1)) ^ (p/(p-1)-1) = Y (radius U s) := by
    rw [← Real.rpow_mul hy'.le, show (p-1)*(p/(p-1)-1) = 1 by field_simp; ring,
      Real.rpow_one]
  have hu := (radius_right (Ioo_subset_Ioc_self hs) h.cu hl).2
  rw [Hexp, hu] at H
  have heq : P U Y p =ᶠ[𝓝 s] (fun x => (Y (radius U x) ^ (p-1)) ^ (p/(p-1))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    have hxpos := hy _ (radius_pos hx h.cu hl)
    unfold P
    rw [← Real.rpow_mul hxpos.le, mul_div_cancel₀ _ hp.ne']
  refine (H.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold D M
  field_simp
  ring

private def DD (m : ℕ) (p K : ℝ) (f U Y : ℝ → ℝ) (s : ℝ) :=
  let r := radius U s
  let z := Y r ^ (p-1)
  let B := M K r
  p / (p-1) * (m * ((K^2-B^2)*z + B*(f s - m*B*z)) * (-Y r)⁻¹ - deriv f s)

private theorem P_second (hf : ∀ s > 0, DifferentiableAt ℝ f s)
    {s : ℝ} (hs : s ∈ Ioo 0 (U 0)) :
    HasDerivAt (deriv (P U Y p)) (DD m p K f U Y s) s := by
  have hl := Hyperbolic.tendsto_zero h hk
  have hr := radius_pos hs h.cu hl
  have dr := radius_deriv h (decreasing h hk) hl (fun _ h' => speed_pos h hk h') hs
  have dz := speed_power_deriv h hk hr
  rw [(radius_right (Ioo_subset_Ioc_self hs) h.cu hl).2] at dz
  have d := ((((M_deriv hk hr).const_mul (m:ℝ)).mul dz).comp s dr).sub (hf s hs.1).hasDerivAt
  have H : HasDerivAt (D m p K f U Y) (DD m p K f U Y s) s := by
    refine (d.const_mul (p/(p-1))).congr_deriv ?_
    dsimp only [DD, M]
    ring
  apply H.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
  exact (P_first h hk hx).deriv

private theorem derivative_limit :
    Tendsto (deriv (P U Y p)) (𝓝[<] (U 0))
      (𝓝 (-(p / (((m:ℝ)+1)*(p-1))) * f (U 0))) := by
  have hb := h.pos 0 le_rfl
  have hl := Hyperbolic.tendsto_zero h hk
  have hd := decreasing h hk
  have hc : Tendsto (radius U) (𝓝[<] (U 0)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hrr := (radius_cont h.cu hd hl (U 0) ⟨hb,le_rfl⟩).tendsto
      rw [radius_zero hd, nhdsWithin_Ioc_eq_nhdsLE hb] at hrr
      exact hrr.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
    · filter_upwards [Ioo_mem_nhdsLT hb] with s hs
      exact radius_pos hs h.cu hl
  have hC : Tendsto (C K) (𝓝[>] 0) (𝓝 1) := by
    simpa [C] using ((c_deriv hk 0).continuousAt.continuousWithinAt
      (s := Ioi 0)).tendsto
  have hf := ((h.fc.continuousAt (isOpen_Ioi.mem_nhds hb)).continuousWithinAt
    (s := Iio (U 0))).tendsto
  have H := (tendsto_const_nhds (x:= p/(p-1))).mul (((tendsto_const_nhds
    (x := (m:ℝ))).mul ((hC.comp hc).mul ((speed_asymptotic h hk).comp hc))).sub hf)
  have hp := sub_pos.mpr h.hp
  rw [show p/(p-1) * (m * (1 * (f (U 0) / ((m:ℝ)+1))) - f (U 0)) =
      -(p / (((m:ℝ)+1)*(p-1))) * f (U 0) by field_simp; ring] at H
  refine H.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hb] with s hs
  rw [(P_first h hk hs).deriv]
  dsimp only [D, M, Function.comp_apply]
  ring

/-- The left derivative at the pole, obtained as a limit of interior derivatives. -/
theorem phase_endpoint :
    HasDerivWithinAt (P U Y p) (-(p / (((m:ℝ)+1)*(p-1))) * f (U 0))
      (Iic (U 0)) (U 0) := by
  have hb := h.pos 0 le_rfl
  have hl := Hyperbolic.tendsto_zero h hk
  have hpc : ContinuousOn (P U Y p) (Ioc 0 (U 0)) :=
    (h.cy.comp (radius_cont h.cu (decreasing h hk) hl)
      (fun _ hs => (radius_right hs h.cu hl).1)).rpow_const
      (fun _ _ => Or.inr ((zero_lt_one.trans h.hp).le))
  apply hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 (U 0)) _
    ((hpc (U 0) ⟨hb,le_rfl⟩).mono Ioo_subset_Ioc_self)
    (Ioo_mem_nhdsLT hb) (derivative_limit h hk)
  exact fun _ hs => (P_first h hk hs).differentiableAt.differentiableWithinAt

omit h hk in
private theorem phase_algebra (m p K y z B v w : ℝ) (hp : 1 < p) (hy : 0 < y) :
    let d₁ := p/(p-1) * (m*B*z - v)
    let d₂ := p/(p-1) * (m * ((K^2-B^2)*z + B*(v - m*B*z)) * (-y)⁻¹ - w)
    m * (z*y) * ((p-1)/p * d₂ + w) + m^2*K^2*z^2 =
      ((p-1)/p * d₁ + v) * ((m+1)*(p-1)/p * d₁ + v) := by
  have hp0 := zero_lt_one.trans hp
  have hp1 := sub_pos.mpr hp
  have inv : ∀ x : ℝ, (p-1)/p * (p/(p-1) * x) = x := by
    intro x
    field_simp
  dsimp only
  rw [show (m+1)*(p-1)/p = (m+1)*((p-1)/p) by ring, mul_assoc (m+1), inv, inv]
  rw [inv_neg, sub_add_cancel]
  field_simp
  ring

private theorem phase_equation (hf : ∀ s > 0, DifferentiableAt ℝ f s)
    {s : ℝ} (hs : s ∈ Ioo 0 (U 0)) :
    (m:ℝ) * P U Y p s * ((p-1)/p * deriv (deriv (P U Y p)) s + deriv f s) +
      (m:ℝ)^2*K^2 * (P U Y p s)^(2-2/p) =
      ((p-1)/p * deriv (P U Y p) s + f s) *
        (((m:ℝ)+1)*(p-1)/p * deriv (P U Y p) s + f s) := by
  have hr := radius_pos hs h.cu (Hyperbolic.tendsto_zero h hk)
  have hy := speed_pos h hk hr
  have hp0 := zero_lt_one.trans h.hp
  have hpow : (P U Y p s) ^ (2-2/p) = (Y (radius U s) ^ (p-1)) ^ (2:ℕ) := by
    unfold P
    rw [← Real.rpow_mul hy.le, ← Real.rpow_mul_natCast hy.le]
    congr 1
    push_cast
    field_simp
  have heq : P U Y p s = Y (radius U s) ^ (p-1) * Y (radius U s) := by
    rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
    rfl
  rw [(P_second h hk hf hs).deriv, (P_first h hk hs).deriv, hpow, heq]
  exact phase_algebra (m:ℝ) p K (Y (radius U s)) (Y (radius U s) ^ (p-1))
    (M K (radius U s)) (f s) (deriv f s) h.hp hy

private theorem phase_contDiff (hf : ∀ s > 0, DifferentiableAt ℝ f s) :
    ContDiffOn ℝ 1 (P U Y p) (Ioc 0 (U 0)) := by
  have hb := h.pos 0 le_rfl
  have he := (phase_endpoint h hk).mono (Ioc_subset_Iic_self (a := (0:ℝ)))
  have hd : DifferentiableOn ℝ (P U Y p) (Ioc 0 (U 0)) := by
    intro s hs
    rcases hs.2.eq_or_lt with hsb | hsb
    · subst s
      exact he.differentiableWithinAt
    · exact (P_first h hk ⟨hs.1, hsb⟩).differentiableAt.differentiableWithinAt
  have hi : ∀ s ∈ Ioo 0 (U 0), derivWithin (P U Y p) (Ioc 0 (U 0)) s =
      deriv (P U Y p) s :=
    fun _ hs => derivWithin_of_mem_nhds
      (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Ioc_self)
  apply (contDiffOn_succ_iff_derivWithin (n := 0) (uniqueDiffOn_Ioc 0 (U 0))).mpr
  refine ⟨hd, by simp, contDiffOn_zero.mpr ?_⟩
  intro s hs
  rcases hs.2.eq_or_lt with hsb | hsb
  · subst s
    apply ContinuousWithinAt.mono _ Ioc_subset_Iic_self
    rw [← continuousWithinAt_Iio_iff_Iic]
    unfold ContinuousWithinAt
    rw [he.derivWithin (uniqueDiffOn_Ioc _ _ _ ⟨hb, le_rfl⟩)]
    refine (derivative_limit h hk).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hb] with t ht
    exact (hi _ ht).symm
  · have hsi : s ∈ Ioo 0 (U 0) := ⟨hs.1, hsb⟩
    apply ContinuousAt.continuousWithinAt
    apply (P_second h hk hf hsi).continuousAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hsi] with t ht
    exact hi _ ht

theorem phase_zero : P U Y p (U 0) = 0 := by
  unfold P
  rw [radius_zero (decreasing h hk), h.pole, Real.zero_rpow (zero_lt_one.trans h.hp).ne']

/-- Lemma 4.8. The phase is C¹ up to the top height and satisfies the
second-order equation on the open height interval. The derivative at the
right endpoint is a derivative from the left. -/
theorem lemma_4_8 (hf : ∀ s > 0, DifferentiableAt ℝ f s) :
    ContDiffOn ℝ 1 (P U Y p) (Ioc 0 (U 0)) ∧ P U Y p (U 0) = 0 ∧
    HasDerivWithinAt (P U Y p) (-(p / (((m:ℝ)+1)*(p-1))) * f (U 0))
      (Iic (U 0)) (U 0) ∧
    ∀ s ∈ Ioo 0 (U 0), DifferentiableAt ℝ (deriv (P U Y p)) s ∧
      (m:ℝ) * P U Y p s * ((p-1)/p * deriv (deriv (P U Y p)) s + deriv f s) +
        (m:ℝ)^2*K^2 * (P U Y p s)^(2-2/p) =
        ((p-1)/p * deriv (P U Y p) s + f s) *
          (((m:ℝ)+1)*(p-1)/p * deriv (P U Y p) s + f s) :=
  ⟨phase_contDiff h hk hf, phase_zero h hk, phase_endpoint h hk,
    fun _ hs => ⟨(P_second h hk hf hs).differentiableAt, phase_equation h hk hf hs⟩⟩

theorem phase_value {r : ℝ} (hr : 0 ≤ r) : P U Y p (U r) = Y r ^ p := by
  have he : radius U (U r) = r :=
    (decreasing h hk).injOn (invFunOn_apply_mem hr) hr (invFunOn_apply_eq hr)
  rw [P, he]

/-- The pole limit in Proposition 4.10 follows from the one-sided phase derivative. -/
theorem pole_ratio :
    Tendsto (fun r => Y r ^ p / (U 0 - U r)) (𝓝[>] 0)
      (𝓝 (p / (((m:ℝ)+1)*(p-1)) * f (U 0))) := by
  have hu : Tendsto U (𝓝[>] 0) (𝓝[<] (U 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((h.cu 0 le_rfl).mono Ioi_subset_Ici_self).tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact decreasing h hk le_rfl (Ioi_subset_Ici_self hr) hr
  have hd := (phase_endpoint h hk).mono Iio_subset_Iic_self
  have hlim := ((hasDerivWithinAt_iff_tendsto_slope'
    (show U 0 ∉ Iio (U 0) from lt_irrefl (U 0))).mp hd).comp hu
  have hn := hlim.neg
  rw [neg_mul, neg_neg] at hn
  refine hn.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp only [Function.comp_apply]
  rw [slope_def_field, phase_zero h hk, phase_value h hk (Ioi_subset_Ici_self hr),
    sub_zero, ← div_neg, neg_sub]

end
end PLaplace.Phase

