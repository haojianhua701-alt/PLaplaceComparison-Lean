module

public import WeakRay
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-!
# Strict curvature comparison and continuity of the radial integral

The Wronskian of the two model radii has positive derivative away from
zero. This argument includes a flat lower parameter. The limit argument
also allows moving endpoints and bounded pointwise convergence of sources.
-/

noncomputable section
namespace PLaplace.WeakRay

open Set Filter Topology MeasureTheory Existence Flux

variable {m : ℕ} {p K k R s t : ℝ} {h : ℝ → ℝ}

theorem weight_ratio_strict (hK : 0 ≤ K) (hk : K < k) (hs : 0 < s) (hst : s < t) :
    weight k s / weight k t < weight K s / weight K t := by
  have hk0 := hK.trans hk.le
  let W := fun r => C k r * weight K r - weight k r * C K r
  have hW (r : ℝ) : HasDerivAt W ((k^2 - K^2) * weight k r * weight K r) r := by
    have a := ((Polar.model_second hk0 r).fun_mul (Polar.model_deriv hK r)).fun_sub
      ((Polar.model_deriv hk0 r).fun_mul (Polar.model_second hK r))
    exact a.congr_deriv (by ring)
  have hWmono : StrictMonoOn W (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun r _ => (hW r).continuousAt.continuousWithinAt
    intro r hr
    rw [interior_Ici] at hr
    rw [(hW r).deriv]
    exact mul_pos (mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hk hK two_ne_zero))
      (weight_pos k hk0 r hr)) (weight_pos K hK r hr)
  have hq (r : ℝ) (hr : 0 < r) :=
    (Polar.model_deriv hk0 r).fun_div (Polar.model_deriv hK r) (weight_pos K hK r hr).ne'
  have hmono : StrictMonoOn (fun r => weight k r / weight K r) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun r hr => (hq r hr).continuousAt.continuousWithinAt
    intro r hr
    have hr' : 0 < r := interior_subset hr
    have hw : 0 < W r := by
      simpa only [W, weight_zero, mul_zero, zero_mul, sub_zero] using
        hWmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr'.le) hr'
    rw [(hq r hr').deriv]
    exact div_pos hw (sq_pos_of_pos (weight_pos K hK r hr'))
  have ht := hs.trans hst
  have hlt := (div_lt_div_iff₀ (weight_pos K hK s hs) (weight_pos K hK t ht)).mp
    (hmono hs ht hst)
  rw [div_lt_div_iff₀ (weight_pos k hk0 t ht) (weight_pos K hK t ht)]
  exact hlt.trans_eq (mul_comm _ _)

private theorem flux_integral (m : ℕ) (k t : ℝ) (h : ℝ → ℝ) :
    flux m k h t = ∫ s in (0:ℝ)..t, (weight k s / weight k t) ^ m * h s := by
  rw [flux, primitive, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [div_pow, div_mul_eq_mul_div]

theorem flux_strict (hm : 0 < m) (hK : 0 ≤ K) (hk : K < k) (ht : 0 < t)
    (hc : ContinuousOn h (Icc 0 t)) (hpos : ∀ s ∈ Icc 0 t, 0 < h s) :
    flux m k h t < flux m K h t := by
  have hcont (a : ℝ) : ContinuousOn
      (fun s => (weight a s / weight a t) ^ m * h s) (Icc 0 t) :=
    (((weight_cont a).div_const _).pow m).continuousOn.mul hc
  have hkt := weight_pos k (hK.trans hk.le) t ht
  have hlt (s : ℝ) (hs : s ∈ Ioo 0 t) :
      (weight k s / weight k t) ^ m * h s < (weight K s / weight K t) ^ m * h s :=
    mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (weight_ratio_strict hK hk hs.1 hs.2)
        (div_pos (weight_pos k (hK.trans hk.le) s hs.1) hkt).le hm.ne')
      (hpos s (Ioo_subset_Icc_self hs))
  rw [flux_integral, flux_integral]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    ht (hcont k) (hcont K)
  · intro s hs
    rcases hs.2.eq_or_lt with he | he
    · subst s
      rw [div_self hkt.ne', div_self (weight_pos K hK t ht).ne']
    exact (hlt s ⟨hs.1,he⟩).le
  · obtain ⟨s,hs⟩ := nonempty_Ioo.mpr ht
    exact ⟨s,Ioo_subset_Icc_self hs,hlt s hs⟩

/-- Formula (strictI), including the comparison with the Euclidean integral. -/
theorem barrier_strict (hm : 0 < m) (hp : 1 < p) (hK : 0 ≤ K) (hk : K < k) (hR : 0 < R)
    (hc : ContinuousOn h (Icc 0 R)) (hpos : ∀ t ∈ Icc 0 R, 0 < h t) :
    barrier m p k h R < barrier m p K h R := by
  have hn (t : ℝ) (ht : t ∈ Icc 0 R) := (hpos t ht).le
  have hkt := hK.trans hk.le
  obtain ⟨_,_,hb⟩ := flux_bounds m hkt hR hc hn
  have hs (t : ℝ) (ht : t ∈ Ioc 0 R) :
      speed m p (weight k) h t < speed m p (weight K) h t := by
    have hsub : Icc 0 t ⊆ Icc 0 R := Icc_subset_Icc_right ht.2
    exact Real.rpow_lt_rpow (hb t ⟨ht.1.le,ht.2⟩).1
      (flux_strict hm hK hk ht.1 (hc.mono hsub) (fun s hst => hpos s (hsub hst)))
      (inv_pos.mpr (sub_pos.mpr hp))
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hR
    (barrier_spec m hp hkt hR hc hn).1 (barrier_spec m hp hK hR hc hn).1
    (fun t ht => (hs t ht).le) ⟨R, right_mem_Icc.mpr hR.le, hs R ⟨hR,le_rfl⟩⟩

variable {f U Y : ℝ → ℝ}

/-- The integrated equation is valid up to any radius on the positive
branch. The profile is allowed to reach zero beyond that radius. -/
theorem barrier_branch (h : InitialBranch m p (weight k) f U Y) (hk : 0 ≤ k)
    (hR : 0 < R) (hU : ∀ t ∈ Icc 0 R, 0 < U t) :
    barrier m p k (f ∘ U) R = U 0 - U R := by
  have hc : ContinuousOn (f ∘ U) (Icc 0 R) :=
    h.fc.comp (h.cu.mono Icc_subset_Ici_self) (fun t ht => hU t ht)
  have hY (t : ℝ) (ht : t ∈ Ioo 0 R) : speed m p (weight k) (f ∘ U) t = Y t := by
    have hflux : (∫ a in (0:ℝ)..t, weight k a ^ m * (f ∘ U) a) =
        weight k t ^ m * Y t ^ (p-1) := by
      have hcont : ContinuousOn (fun a => weight k a ^ m * Y a ^ (p-1)) (Icc 0 t) :=
        ((weight_cont k).pow m).continuousOn.mul
          ((h.cy.mono Icc_subset_Ici_self).rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr h.hp.le)))
      have hi : ContinuousOn (fun a => weight k a ^ m * (f ∘ U) a) (Icc 0 t) :=
        ((weight_cont k).pow m).continuousOn.mul (hc.mono (Icc_subset_Icc_right ht.2.le))
      simpa only [Function.comp_apply, weight_zero, zero_pow h.hm.ne', zero_mul, sub_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le hcont
          (fun a ha => h.flux a ha.1 (fun b hb =>
            hU b ⟨hb.1,hb.2.trans (ha.2.le.trans ht.2.le)⟩)) (hi.intervalIntegrable_of_Icc ht.1.le)
    rw [speed,hflux,mul_div_cancel_left₀ _ (pow_pos (weight_pos k hk t ht.1) m).ne',
      Real.rpow_rpow_inv (h.nonneg _ ht.1.le) (sub_pos.mpr h.hp).ne']
  have hdrop : ContinuousOn (fun t => U 0 - U t) (Icc 0 R) :=
    continuousOn_const.sub (h.cu.mono Icc_subset_Ici_self)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt (fun a => U 0 - U a) (speed m p (weight k) (f ∘ U) t) t := by
    rw [hY t ht]
    simpa only [neg_neg] using
      (h.du t ht.1 (fun a ha => hU a ⟨ha.1,ha.2.trans ht.2.le⟩)).const_sub (U 0)
  have hs := (barrier_spec m h.hp hk hR hc (fun a ha => (h.fpos _ (hU a ha)).le)).1
  simpa only [barrier,sub_self,sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hdrop hd
      (hs.intervalIntegrable_of_Icc hR.le)

theorem barrier_branch_strict (h : InitialBranch m p (weight k) f U Y)
    (hK : 0 ≤ K) (hk : K < k) (hR : 0 < R) (hU : ∀ t ∈ Icc 0 R, 0 < U t) :
    U 0 - U R < barrier m p K (f ∘ U) R := by
  rw [← barrier_branch h (hK.trans hk.le) hR hU]
  exact barrier_strict h.hm h.hp hK hk hR
    (h.fc.comp (h.cu.mono Icc_subset_Ici_self) (fun t ht => hU t ht))
    (fun t ht => h.fpos _ (hU t ht))

variable {κ r : ℕ → ℝ} {H : ℕ → ℝ → ℝ} {B : ℝ}

/-- Pointwise convergence is sufficient up to the limiting radius, provided
the nonnegative continuous sources have a common bound on the whole interval. -/
theorem barrier_moving_limit (m : ℕ) (hp : 1 < p) (hK : 0 ≤ K)
    (ht : t ∈ Icc 0 R) (hr : ∀ j, r j ∈ Icc 0 R) (hrt : Tendsto r atTop (𝓝 t))
    (hκ : ∀ j, 0 ≤ κ j) (hκlim : Tendsto κ atTop (𝓝 K))
    (hH : ∀ j, ContinuousOn (H j) (Icc 0 R))
    (hB : ∀ j, ∀ a ∈ Icc 0 R, H j a ∈ Icc 0 B)
    (hlim : ∀ a ∈ Ico 0 t, Tendsto (fun j => H j a) atTop (𝓝 (h a))) :
    Tendsto (fun j => barrier m p (κ j) (H j) (r j)) atTop (𝓝 (barrier m p K h t)) := by
  have hR := ht.1.trans ht.2
  let G := fun j a => H j (min (max a 0) R)
  have hmem (a : ℝ) : min (max a 0) R ∈ Icc (0:ℝ) R :=
    ⟨le_min (le_max_right _ _) hR, min_le_right _ _⟩
  have he (j : ℕ) (a : ℝ) (ha : a ∈ Icc 0 R) : G j a = H j a := by
    simp only [G,max_eq_left ha.1,min_eq_left ha.2]
  have hc (j : ℕ) : ContinuousOn (G j) (Ici 0) :=
    ((hH j).comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      hmem).continuousOn
  have hb (j : ℕ) (a : ℝ) (_ : 0 ≤ a) : G j a ∈ Icc 0 B := hB j _ (hmem a)
  have hs (j : ℕ) := speed_spec (m := m) hp (weight_cont (κ j)).continuousOn
    (weight_pos (κ j) (hκ j)) (weight_mono (κ j) (hκ j)) (hc j) (hb j)
  have hB0 := ((hb 0 0 le_rfl).1.trans (hb 0 0 le_rfl).2)
  have hspeed (j : ℕ) (a : ℝ) (ha : a ∈ Icc 0 R) :
      |speed m p (weight (κ j)) (G j) a| ≤ (R*B) ^ ((p-1)⁻¹) := by
    have hv := (hs j).2.2.1 a ha.1
    rw [abs_of_nonneg hv.1]
    exact hv.2.trans (Real.rpow_le_rpow (mul_nonneg ha.1 hB0)
      (mul_le_mul_of_nonneg_right ha.2 hB0) (inv_nonneg.mpr (sub_nonneg.mpr hp.le)))
  have hl (a : ℝ) (ha : a ∈ Ico 0 t) :
      Tendsto (fun j => speed m p (weight (κ j)) (G j) a) atTop
        (𝓝 (speed m p (weight K) h a)) := by
    have haR : a ∈ Icc 0 R := ⟨ha.1,ha.2.le.trans ht.2⟩
    apply moving_speed (m := m) (W := fun j => weight (κ j)) (x := fun _ => a)
      hp haR (fun _ => haR) tendsto_const_nhds
      (fun j => (weight_cont (κ j)).continuousOn)
      (fun j => weight_pos _ (hκ j)) (fun j => weight_mono _ (hκ j))
      (fun j => weight_zero _) (weight_pos K hK)
      (fun _ _ => weight_tendsto hκlim tendsto_const_nhds)
      (weight_tendsto hκlim tendsto_const_nhds) hc hb
    intro b hba
    exact (hlim b ⟨hba.1,hba.2.trans ha.2⟩).congr'
      (.of_forall fun j => (he j b ⟨hba.1,hba.2.le.trans haR.2⟩).symm)
  have hi := moving_integral ht hr hrt (fun j => (hs j).1) hspeed hl
  apply hi.congr'
  refine .of_forall fun j => intervalIntegral.integral_congr ?_
  rw [uIcc_of_le (hr j).1]
  intro a ha
  exact speed_congr ha.1 (fun b hb' => he j b ⟨hb'.1,hb'.2.trans (ha.2.trans (hr j).2)⟩)

/-- Joint sequential continuity at a fixed radius, also when K = 0. -/
theorem barrier_tendsto (m : ℕ) (hp : 1 < p) (hK : 0 ≤ K) (hR : 0 < R)
    (hκ : ∀ j, 0 ≤ κ j) (hκlim : Tendsto κ atTop (𝓝 K))
    (hH : ∀ j, ContinuousOn (H j) (Icc 0 R))
    (hH0 : ∀ j, ∀ a ∈ Icc 0 R, 0 ≤ H j a)
    (hlim : TendstoUniformlyOn H h atTop (Icc 0 R)) :
    Tendsto (fun j => barrier m p (κ j) (H j) R) atTop (𝓝 (barrier m p K h R)) := by
  have hc := hlim.continuousOn (Eventually.of_forall hH).frequently
  obtain ⟨a,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR.le) hc
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hlim 1 one_pos)
  apply (tendsto_add_atTop_iff_nat N).mp
  have hr : R ∈ Icc 0 R := right_mem_Icc.mpr hR.le
  apply barrier_moving_limit (B := h a + 1) (κ := fun j => κ (j+N))
    (H := fun j => H (j+N)) (r := fun _ => R) m hp hK hr (fun _ => hr) tendsto_const_nhds
    (fun j => hκ _) (hκlim.comp (tendsto_add_atTop_nat N)) (fun j => hH _)
  · intro j b hb
    refine ⟨hH0 _ b hb,?_⟩
    have hd := hN (j+N) (Nat.le_add_left N j) b hb
    rw [Real.dist_eq] at hd
    linarith only [(abs_lt.mp hd).1, show h b ≤ h a from hmax hb]
  intro b hb
  exact (hlim.tendsto_at (Ico_subset_Icc_self hb)).comp (tendsto_add_atTop_nat N)

end PLaplace.WeakRay
end
