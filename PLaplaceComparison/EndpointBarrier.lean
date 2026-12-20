module

public import PLaplaceComparison.SpectralEndpoint
public import PLaplaceComparison.Problem
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section


/-!
# A height-dependent upper barrier at the bottom of the spectrum

Write a = (n-1)K/p. At a first contact of the logarithmic slope
with y(U) = a + d/log U, the time derivative of y(U)^(p-1) equals
(p-1)y(U)^(p-1)d/(log U)^2. The quadratic vanishing of the
characteristic at a and the source error O(U^ε) force the derivative
of the logarithmic slope power to be strictly smaller.
-/

namespace PLaplace.Hyperbolic
open Set Filter Topology Flux
noncomputable section
variable {m : ℕ} {p K a d ε : ℝ} {f U Y : ℝ → ℝ}

theorem quadratic_characteristic (hm : 0 < m) (hp : 1 < p) (hk : 0 < K)
    (ha : a = (m:ℝ)*K/p) :
    ∃ B > 0, ∀ x ∈ Ico (a/2) a, characteristic m p K (a^p) x ≤ B*(a-x)^2 := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp' := zero_lt_one.trans hp
  have hq := sub_pos.mpr hp
  have ha' : 0 < a := ha.symm ▸ div_pos (mul_pos hm' hk) hp'
  have he : characteristic m p K (a^p) a = 0 := by
    rw [ha,characteristic_center hm hk hp,sub_self]
  let B := p*(p-1)*(a^(p-1)/(a/2))
  refine ⟨B,by unfold B; positivity,?_⟩
  intro x hx
  have hx' : 0 < x := (half_pos ha').trans_le hx.1
  obtain ⟨u,hu,hder⟩ := exists_hasDerivAt_eq_slope (characteristic m p K (a^p))
    (fun u => p*(p-1)*u^(p-1-1)*(u-(m:ℝ)*K/p)) hx.2
    (characteristic_cont _ _ _ hp).continuousOn
    (fun u hu => characteristic_deriv _ _ _ hp (hx'.trans hu.1))
  have hu' := hx'.trans hu.1
  have hpow : u^(p-1-1) ≤ a^(p-1)/(a/2) := by
    rw [Real.rpow_sub_one hu'.ne']
    exact div_le_div₀ (Real.rpow_pos_of_pos ha' _).le (Real.rpow_le_rpow hu'.le hu.2.le hq.le)
      (half_pos ha') (hx.1.trans hu.1.le)
  rw [he,← ha,eq_div_iff (sub_pos.mpr hx.2).ne'] at hder
  have hbound : p*(p-1)*u^(p-1-1)*(a-u) ≤ B*(a-x) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hpow (mul_pos hp' hq).le)
      (sub_le_sub_left hu.1.le a) (sub_pos.mpr hu.2).le (by unfold B; positivity)
  have ht := mul_le_mul_of_nonneg_right hbound (sub_pos.mpr hx.2).le
  linarith only [ht,hder]

private theorem power_log_small (hε : 0 < ε) :
    Tendsto (fun x : ℝ => x^ε * (Real.log x)^2) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (half_pos hε)).pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [show x^ε = x^(ε/2) * x^(ε/2) by rw [← Real.rpow_add hx',add_halves]]
  ring

private theorem choose_barrier (hm : 0 < m) (hp : 1 < p) (hk : 0 < K)
    (ha : a = (m:ℝ)*K/p) (hε : 0 < ε)
    (hO : (fun s => f s / s^(p-1) - a^p) =O[𝓝[>] 0] (fun s => s^ε)) :
    ∃ d > 0, ∃ b > 0, ∀ s ∈ Ioo 0 b, Real.log s < 0 ∧
      0 < a + d / Real.log s ∧ a + d / Real.log s < a ∧
      characteristic m p K (f s / s^(p-1)) (a + d / Real.log s) <
        (p-1)*(a + d / Real.log s)^(p-1)*d / (Real.log s)^2 := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp' := zero_lt_one.trans hp
  have hq := sub_pos.mpr hp
  have ha' : 0 < a := by rw [ha]; positivity
  obtain ⟨B,hB,hbound⟩ := quadratic_characteristic hm hp hk ha
  let d := (p-1)*(a/2)^(p-1)/(3*B)
  have hd : 0 < d := by unfold d; positivity
  have he : (p-1)*(a/2)^(p-1) = 3*B*d := (mul_div_cancel₀ _ (by positivity : 3*B ≠ 0)).symm
  obtain ⟨C,hC⟩ := hO.bound
  have h1 : Tendsto (fun s => a + d/Real.log s) (𝓝[>] 0) (𝓝 a) := by
    simpa only [add_zero] using (Real.tendsto_log_nhdsGT_zero.const_div_atBot d).const_add a
  have h2 : Tendsto (fun s => C*(s^ε * (Real.log s)^2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (power_log_small hε).const_mul C
  have h3 := h1.eventually (lt_mem_nhds (half_lt_self ha'))
  have h4 := h2.eventually (gt_mem_nhds (show 0 < B*d^2 by positivity))
  obtain ⟨b,hb,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)).and
      (h3.and (h4.and hC)))
  refine ⟨d,hd,b,hb,?_⟩
  intro s hs
  obtain ⟨hl,hlo,hsm,hcs⟩ := hsmall hs
  let y := a + d / Real.log s
  have hl' : Real.log s < 0 := hl
  have hy : a/2 < y := hlo
  have hy' : y < a := add_lt_of_neg_right a (div_neg_of_pos_of_neg hd hl')
  refine ⟨hl',(half_pos ha').trans hy,hy',?_⟩
  change ‖f s / s^(p-1) - a^p‖ ≤ C * ‖s^ε‖ at hcs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hs.1 _)] at hcs
  have hsmall' : C*(s^ε * (Real.log s)^2) < B*d^2 := hsm
  have hlsq := sq_pos_of_ne_zero hl'.ne
  have hE := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hcs) hlsq.le
  have hP := mul_le_mul_of_nonneg_right (hbound y ⟨hy.le,hy'⟩) hlsq.le
  have hid : B*(a-y)^2 * (Real.log s)^2 = B*d^2 := by
    dsimp [y]
    rw [sub_add_cancel_left, neg_sq, div_pow, mul_assoc, div_mul_cancel₀ _ hlsq.ne']
  rw [hid] at hP
  have hD := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (half_pos ha').le hy.le hq.le) hq.le) hd.le
  rw [he] at hD
  change characteristic m p K (f s / s^(p-1)) y < (p-1)*y^(p-1)*d / (Real.log s)^2
  apply (lt_div_iff₀ hlsq).mpr
  unfold characteristic at hP ⊢
  linarith only [hP,hD,hE,hsmall',show 0 < B*d^2 by positivity]

private theorem barrier_deriv (h : InitialBranch m p (S K) f U Y)
    {r : ℝ} (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t)
    (hl : Real.log (U r) < 0) (hy : 0 < a + d/Real.log (U r))
    (he : Y r / U r = a + d/Real.log (U r)) :
    HasDerivAt (fun t => (a + d / Real.log (U t))^(p-1))
      ((p-1)*(a+d/Real.log (U r))^(p-1)*d / (Real.log (U r))^2) r := by
  have hU := hu _ (right_mem_Icc.mpr hr.le)
  have hx := (h.du r hr hu).log hU.ne'
  have hi : HasDerivAt (fun t => a+d/Real.log (U t))
      (d*(a+d/Real.log (U r))/(Real.log (U r))^2) r := by
    convert (((hasDerivAt_const r d).div hx hl.ne).const_add a) using 1
    rw [← he]
    ring
  convert hi.rpow_const (p := p-1) (Or.inl hy.ne') using 1
  rw [Real.rpow_sub_one hy.ne' (p-1)]
  generalize a + d / Real.log (U r) = z at hy ⊢
  calc
    _ = (p-1)*(z^(p-1)/z*z)*d / (Real.log (U r))^2 := by rw [div_mul_cancel₀ _ hy.ne']
    _ = _ := by ring

private theorem compare_variable_barrier
    (h : InitialBranch m p (S K) f U Y) (hk : 0 < K)
    (hbar : ∀ s ∈ Ioc 0 (U 0), Real.log s < 0 ∧
      0 < a + d / Real.log s ∧ a + d / Real.log s < a ∧
      characteristic m p K (f s / s^(p-1)) (a + d / Real.log s) <
        (p-1)*(a + d / Real.log s)^(p-1)*d / (Real.log s)^2)
    {r : ℝ} (hr : 0 ≤ r) (hu : ∀ x ∈ Icc 0 r, 0 < U x) :
    Y r / U r < a := by
  have hp := sub_pos.mpr h.hp
  have hanti : AntitoneOn U (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (h.cu.mono Icc_subset_Ici_self)
    · rw [interior_Icc]
      exact fun x hx => (h.du x hx.1 (fun _ hy =>
        hu _ (Icc_subset_Icc_right hx.2.le hy))).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(h.du x hx.1 (fun _ hy => hu _ (Icc_subset_Icc_right hx.2.le hy))).deriv]
    exact neg_nonpos.mpr (h.nonneg _ hx.1.le)
  have hb (x : ℝ) (hx : x ∈ Icc 0 r) :=
    hbar (U x) ⟨hu _ hx,hanti (left_mem_Icc.mpr hr) hx hx.1⟩
  let y (t : ℝ) := a + d / Real.log (U t)
  have hcont : ContinuousOn y (Icc 0 r) :=
    continuousOn_const.add (continuousOn_const.div
      ((h.cu.mono Icc_subset_Ici_self).log (fun x hx => (hu x hx).ne'))
      (fun x hx => (hb _ hx).1.ne))
  let W (t : ℝ) := (Y t / U t)^(p-1) - y t^(p-1)
  have hw : ContinuousOn W (Icc 0 r) :=
    (((h.cy.mono Icc_subset_Ici_self).div (h.cu.mono Icc_subset_Ici_self)
      (fun t ht => (hu _ ht).ne')).rpow_const (fun _ _ => Or.inr hp.le)).sub
        (hcont.rpow_const (fun _ _ => Or.inr hp.le))
  have h0 : W 0 < 0 := by
    dsimp [W]
    rw [h.pole, zero_div, Real.zero_rpow hp.ne']
    exact sub_neg.mpr (Real.rpow_pos_of_pos (hb _ (left_mem_Icc.mpr hr)).2.1 _)
  have hneg : W r < 0 := by
    apply no_upcross_interval hr hw h0
    intro t ht he
    have hht : t ∈ Icc 0 r := ⟨ht.1.le,ht.2⟩
    obtain ⟨hl,hy,_,hshape⟩ := hb t hht
    have heq : Y t / U t = y t :=
      (Real.rpow_left_inj (div_nonneg (h.nonneg t ht.1.le) (hu _ hht).le)
        hy.le hp.ne').mp (sub_eq_zero.mp he)
    have hut : ∀ x ∈ Icc 0 t, 0 < U x := fun _ hx => hu _ (Icc_subset_Icc_right ht.2 hx)
    refine ⟨_,?_,(Riccati.equation h hk ht.1 hut).sub (barrier_deriv h ht.1 hut hl hy heq)⟩
    rw [heq]
    have hs : K < C K t / S K t := by
      apply (lt_div_iff₀ (s_pos hk ht.1)).mpr
      unfold S C
      rw [mul_div_cancel₀ _ hk.ne']
      exact Real.sinh_lt_cosh _
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.hm
    have hd := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs hm)
      (Real.rpow_pos_of_pos hy (p-1))
    unfold characteristic at hshape
    dsimp [y]
    linarith only [hshape,hd]
  have hry := hb _ (right_mem_Icc.mpr hr)
  exact lt_trans ((Real.rpow_lt_rpow_iff (div_nonneg (h.nonneg _ hr)
    (hu _ (right_mem_Icc.mpr hr)).le) hry.2.1.le hp).mp (sub_neg.mp hneg)) hry.2.2.1

/-- Lemma 4.2 at spectral equality. A one-sided error estimate of power
order suffices in the barrier argument. -/
theorem small_initial_endpoint (hm : 0 < m) (hp : 1 < p) (hk : 0 < K)
    (hε : 0 < ε)
    (hO : (fun s => f s / s^(p-1) - ((m:ℝ)*K/p)^p) =O[𝓝[>] 0] (fun s => s^ε)) :
    ∃ b > 0, ∀ U Y : ℝ → ℝ, InitialBranch m p (S K) f U Y → U 0 < b →
      Radial m p (S K) f U Y ∧ ∀ t ≥ 0, Y t / U t < (m:ℝ)*K/p := by
  obtain ⟨d,_,b,hb,hbar⟩ := choose_barrier hm hp hk rfl hε hO
  refine ⟨b,hb,?_⟩
  intro U Y h hu
  have hz {r : ℝ} (hr : 0 ≤ r) (hpos : ∀ t ∈ Icc 0 r, 0 < U t) :=
    compare_variable_barrier (a := (m:ℝ)*K/p) (d := d) h hk
      (fun s hs => hbar s ⟨hs.1,hs.2.trans_lt hu⟩) hr hpos
  rcases h.alternative (fun t _ => (s_deriv hk t).continuousAt.continuousWithinAt)
      (fun _ ht => s_pos hk ht) with hrad | ⟨R,hR,hzero,hpos,hy,_⟩
  · exact ⟨hrad,fun t ht => hz ht (fun _ hx => hrad.pos _ hx.1)⟩
  have hle : Y R ≤ ((m:ℝ)*K/p) * U R := by
    have hY := (h.cy.continuousAt (Ici_mem_nhds hR)).tendsto
    have hU := (h.cu.continuousAt (Ici_mem_nhds hR)).tendsto
    apply le_of_tendsto_of_tendsto (hY.mono_left (nhdsWithin_le_nhds (s := Iio R)))
      ((tendsto_const_nhds.mul hU).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT hR] with t ht
    exact ((div_lt_iff₀ (hpos t ⟨ht.1.le,ht.2⟩)).mp
      (hz ht.1.le (fun _ hx => hpos _ ⟨hx.1,hx.2.trans_lt ht.2⟩))).le
  rw [hzero, mul_zero] at hle
  exact ((not_le.mpr hy) hle).elim

noncomputable def extend_source (f : ℝ → ℝ) (s : ℝ) : ℝ := if 0 < s then f s else 0

theorem extend_source_pos {s : ℝ} (hs : 0 < s) : extend_source f s = f s :=
  ite_eq_left hs

theorem extend_source_data {l : ℝ} (hp : 1 < p) (hc : ContinuousOn f (Ioi 0))
    (hf : ∀ s > 0, 0 < f s) (hm : MonotoneOn f (Ioi 0))
    (hlim : Tendsto (fun s => f s / s^(p-1)) (𝓝[>] 0) (𝓝 l)) :
    ContinuousOn (extend_source f) (Ici 0) ∧ MonotoneOn (extend_source f) (Ici 0) := by
  have hp' := sub_pos.mpr hp
  constructor
  · intro s hs
    rcases (show 0 ≤ s from hs).eq_or_lt with he | ht
    · subst s
      rw [← insert_Ioi, continuousWithinAt_insert_self]
      have hpow : Tendsto (fun x : ℝ => x^(p-1)) (𝓝[>] 0) (𝓝 0) := by
        have hc' : Continuous (fun x : ℝ => x^(p-1)) :=
          continuous_id.rpow_const (fun _ => Or.inr hp'.le)
        have ht' := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa only [Real.zero_rpow hp'.ne'] using ht'
      have hprod := hlim.mul hpow
      rw [mul_zero] at hprod
      unfold ContinuousWithinAt
      rw [show extend_source f 0 = 0 by simp [extend_source]]
      apply hprod.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 0 < x := hx
      exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx' (p-1)).ne').trans
        (extend_source_pos hx').symm
    apply ContinuousAt.continuousWithinAt
    apply (hc.continuousAt (isOpen_Ioi.mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with x hx
    exact extend_source_pos hx
  intro s hs t ht hst
  rcases (show 0 ≤ s from hs).eq_or_lt with he | hs'
  · subst s
    rcases hst.eq_or_lt with he | ht'
    · exact le_of_eq (congrArg _ he)
    simp only [extend_source_pos ht', show extend_source f 0 = 0 by simp [extend_source]]
    exact (hf _ ht').le
  have ht' := hs'.trans_le hst
  rw [extend_source_pos hs',extend_source_pos ht']
  exact hm hs' ht' hst

/-- The interval of small positive central values in Lemma 4.2 for
each fixed curvature parameter. -/
theorem small_height_interval {l : ℝ} (hm : 0 < m) (hp : 1 < p) (hk : 0 < K)
    (hc : ContinuousOn f (Ioi 0)) (hf : ∀ s > 0, 0 < f s) (hfm : MonotoneOn f (Ioi 0))
    (hlim : Tendsto (fun s => f s / s^(p-1)) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε)) :
    ∃ b > 0, ∀ x ∈ Ioo 0 b, ∃ U Y : ℝ → ℝ, Radial m p (S K) f U Y ∧ U 0 = x ∧
      ∀ t ≥ 0, Y t / U t < (m:ℝ)*K/p := by
  have hb : ∃ b > 0, ∀ U Y : ℝ → ℝ, InitialBranch m p (S K) f U Y → U 0 < b →
      Radial m p (S K) f U Y ∧ ∀ t ≥ 0, Y t / U t < (m:ℝ)*K/p := by
    rcases hle.eq_or_lt with he | hlt
    · obtain ⟨ε,hε,hbound⟩ := hO he
      rw [he] at hbound
      exact small_initial_endpoint hm hp hk hε hbound
    obtain ⟨b,hb,hsmall⟩ := Riccati.small_initial_values hk hlim hlt
    refine ⟨b,hb,?_⟩
    intro U Y h hu
    obtain ⟨hrad,hz⟩ := hsmall U Y h hu
    exact ⟨hrad,fun t ht => (hz t ht).1⟩
  obtain ⟨b,hb',hb⟩ := hb
  obtain ⟨hc',hfm'⟩ := extend_source_data hp hc hf hfm hlim
  refine ⟨b,hb',?_⟩
  intro x hx
  have hg (s : ℝ) (hs : 0 < s) : 0 < extend_source f s :=
    by rw [extend_source_pos hs]; exact hf _ hs
  let d := Problem.ofData K x (extend_source f) hm hp hk.le hx.1 hc' hg hfm'
  have h : InitialBranch m p (S K) (extend_source f) d.U d.Y := by
    rw [← Existence.weight_hyperbolic hk]
    exact d.branch
  have hi : InitialBranch m p (S K) f d.U d.Y := by
    refine ⟨hm,hp,h.initial,h.nonneg,h.pole,h.cu,h.cy,h.du,?_,hf,hfm,hc⟩
    intro r hr hu
    have hflux := h.flux r hr hu
    rw [extend_source_pos (hu _ (right_mem_Icc.mpr hr.le))] at hflux
    exact hflux
  have h0 : d.U 0 = x := d.initial
  obtain ⟨hrad,hz⟩ := hb d.U d.Y hi (h0.trans_lt hx.2)
  exact ⟨d.U,d.Y,hrad,h0,hz⟩

end
end PLaplace.Hyperbolic
