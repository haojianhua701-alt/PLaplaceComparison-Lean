module

public import PLaplaceComparison.TailBound

@[expose] public section


/-!
# The spectral endpoint in Proposition 4.10

At the endpoint the polynomial has a unique nonnegative root. A positive
derivative bound below each smaller level forces the logarithmic slope
eventually above that level for every positive entire branch.
-/

namespace PLaplace.Hyperbolic

open Set Filter Topology Flux
noncomputable section

variable {m : ℕ} {p K l a : ℝ} {f U Y : ℝ → ℝ}

/-- A first contact with a horizontal level cannot have negative derivative. -/
theorem no_upcross_interval {g : ℝ → ℝ} {A r R : ℝ}
    (hR : r ≤ R) (hc : ContinuousOn g (Icc r R)) (h0 : g r < A)
    (hd : ∀ t ∈ Ioc r R, g t = A → ∃ d < 0, HasDerivAt g d t) :
    g R < A := by
  by_contra! hge
  let T := g ⁻¹' ({A} : Set ℝ) ∩ Icc r R
  have hT : IsClosed T := by
    obtain ⟨s, hs, he⟩ := continuousOn_iff_isClosed.mp hc {A} isClosed_singleton
    unfold T
    rw [he]
    exact hs.inter isClosed_Icc
  have exists_le (t : ℝ) (ht : t ∈ Icc r R) (hgt : A ≤ g t) : ∃ x ∈ T, x ≤ t := by
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc ht.1
      (hc.mono (Icc_subset_Icc_right ht.2)) (show A ∈ Icc (g r) (g t) from ⟨h0.le,hgt⟩)
    exact ⟨x, ⟨he, hx.1, hx.2.trans ht.2⟩, hx.2⟩
  obtain ⟨x, hx, _⟩ := exists_le R (right_mem_Icc.mpr hR) hge
  have hm := hT.isLeast_csInf ⟨x,hx⟩ ⟨r, fun _ hy => hy.2.1⟩
  have he : g (sInf T) = A := hm.1.1
  have ht : r < sInf T := lt_of_le_of_ne hm.1.2.1 (fun hh => h0.ne (hh ▸ he))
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

theorem eventually_above {W : ℝ → ℝ} {a B δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn W (Ici a))
    (hd : ∀ t ≥ a, W t ≤ B → ∃ d > δ, HasDerivAt W d t) :
    ∀ᶠ t in atTop, B < W t := by
  have hx : ∃ x ≥ a, B < W x := by
    by_contra! hbound
    exact barrier_at_infinity hδ hc hbound (fun t ht _ => hd t ht (hbound t ht))
  obtain ⟨x,hxa,hx⟩ := hx
  filter_upwards [eventually_ge_atTop x] with y hy
  apply neg_lt_neg_iff.mp
  apply no_upcross_interval (g := fun t => -W t) hy
    (hc.neg.mono (fun t ht => hxa.trans ht.1)) (neg_lt_neg hx)
  intro t ht he
  have he' : W t = B := neg_injective he
  obtain ⟨d,hd',hw⟩ := hd t (hxa.trans ht.1.le) he'.le
  exact ⟨-d,neg_neg_of_pos (hδ.trans hd'),hw.neg⟩

def characteristic (m : ℕ) (p K l x : ℝ) : ℝ :=
  l + (p-1) * x ^ p - (m:ℝ)*K*x^(p-1)

theorem characteristic_cont (m : ℕ) (K l : ℝ) (hp : 1 < p) :
    Continuous (characteristic m p K l) :=
  (continuous_const.add (continuous_const.mul
    (continuous_id.rpow_const (fun _ => Or.inr (zero_lt_one.trans hp).le)))).sub
      (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (sub_pos.mpr hp).le)))

theorem characteristic_deriv (m : ℕ) (K l : ℝ) (hp : 1 < p) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (characteristic m p K l)
      (p*(p-1)*x^(p-1-1)*(x-(m:ℝ)*K/p)) x := by
  have hp' := zero_lt_one.trans hp
  have h₁ := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).const_mul (p-1)).const_add l
  have h₂ := (Real.hasDerivAt_rpow_const (p := p-1) (Or.inl hx.ne')).const_mul ((m:ℝ)*K)
  refine (h₁.fun_sub h₂).congr_deriv (Eq.symm ?_)
  rw [Real.rpow_sub_one hx.ne' (p-1)]
  field_simp

theorem characteristic_left (m : ℕ) (K l : ℝ) (hp : 1 < p) :
    StrictAntiOn (characteristic m p K l) (Icc 0 ((m:ℝ)*K/p)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (characteristic_cont m K l hp).continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(characteristic_deriv m K l hp hx.1).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (zero_lt_one.trans hp)
    (sub_pos.mpr hp)) (Real.rpow_pos_of_pos hx.1 _)) (sub_neg.mpr hx.2)

theorem characteristic_right (m : ℕ) {K l : ℝ} (hp : 1 < p) (hk : 0 < K) :
    StrictMonoOn (characteristic m p K l) (Ici ((m:ℝ)*K/p)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (characteristic_cont m K l hp).continuousOn
  rw [interior_Ici]
  intro x hx
  have hp' := zero_lt_one.trans hp
  have hx' : 0 < x := lt_of_le_of_lt (by positivity : 0 ≤ (m:ℝ)*K/p) hx
  rw [(characteristic_deriv m K l hp hx').deriv]
  exact mul_pos (mul_pos (mul_pos hp' (sub_pos.mpr hp))
    (Real.rpow_pos_of_pos hx' _)) (sub_pos.mpr hx)

theorem characteristic_center (hm : 0 < m) (hk : 0 < K) (hp : 1 < p) (l : ℝ) :
    characteristic m p K l ((m:ℝ)*K/p) = l - ((m:ℝ)*K/p)^p := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp' := zero_lt_one.trans hp
  have ha : 0 < (m:ℝ)*K/p := div_pos (mul_pos hm' hk) hp'
  unfold characteristic
  rw [Real.rpow_sub_one ha.ne']
  field_simp
  ring

theorem characteristic_endpoint (hm : 0 < m) (hk : 0 < K) (hp : 1 < p) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ characteristic m p K (((m:ℝ)*K/p)^p) x = 0}
      ((m:ℝ)*K/p) := by
  have hp' := zero_lt_one.trans hp
  have he := (characteristic_center hm hk hp (((m:ℝ)*K/p)^p)).trans (sub_self _)
  refine ⟨⟨by positivity,he⟩,?_⟩
  intro x hx
  by_contra! hlt
  have hgt := characteristic_right (l := ((m:ℝ)*K/p)^p) m hp hk le_rfl hlt.le hlt
  exact hgt.ne (he.trans hx.2.symm)

variable (h : Radial m p (S K) f U Y) (hk : 0 < K)
include h hk

/-- If the limiting characteristic is positive on [0,c], the logarithmic
slope eventually exceeds c. -/
theorem lower_from_gap {c l : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun s => f s / s ^ (p-1)) (𝓝[>] 0) (𝓝 l))
    (hpos : ∀ x ∈ Icc 0 c, 0 < characteristic m p K l x) :
    ∀ᶠ t in atTop, c < Y t / U t := by
  let z (t : ℝ) := Y t / U t
  let W (t : ℝ) := z t ^ (p-1)
  have hp := sub_pos.mpr h.hp
  obtain ⟨u,hu',hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hc.le)
    (characteristic_cont m K l h.hp).continuousOn
  let δ := characteristic m p K l u / 3
  have hδ : 0 < δ := div_pos (hpos u hu') (by norm_num)
  have hgap (x : ℝ) (hx : x ∈ Icc 0 c) : 3 * δ ≤ characteristic m p K l x := by
    dsimp [δ]
    rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    exact hmin hx
  have hu : Tendsto U atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_zero h hk, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact h.pos _ ht
  have hH : ∀ᶠ t in atTop, l - δ < f (U t) / U t ^ (p-1) :=
    (hlim.comp hu).eventually (lt_mem_nhds (sub_lt_self _ hδ))
  have hcp := Real.rpow_pos_of_pos hc (p-1)
  have hM : ∀ᶠ t in atTop, (m : ℝ) * (C K t / S K t) < (m : ℝ) * K + δ / c ^ (p-1) :=
    ((shape_limit hk).const_mul (m : ℝ)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (div_pos hδ hcp)))
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and (hH.and hM))
  have hw : ContinuousOn W (Ici a) := fun x hx =>
    (Riccati.radial_equation h hk (ha x hx).1).continuousAt.continuousWithinAt
  have hgt : ∀ᶠ t in atTop, c^(p-1) < W t := by
    apply eventually_above hδ hw
    intro x hx hxw
    obtain ⟨hx',hHx,hMx⟩ := ha x hx
    have hxp : 0 < z x := div_pos (speed_pos h hk hx') (h.pos _ hx'.le)
    have hg := hgap (z x) ⟨hxp.le,(Real.rpow_le_rpow_iff hxp.le hc.le hp).mp hxw⟩
    have hdiff : ((m : ℝ) * (C K x / S K x) - (m : ℝ) * K) * z x ^ (p-1) ≤ δ := by
      have he : (m : ℝ) * (C K x / S K x) - (m : ℝ) * K ≤ δ / c ^ (p-1) := by
        linarith only [hMx]
      exact (mul_le_mul he hxw (Real.rpow_pos_of_pos hxp _).le
        (div_pos hδ hcp).le).trans_eq (div_mul_cancel₀ _ hcp.ne')
    refine ⟨_,?_,Riccati.radial_equation h hk hx'⟩
    unfold characteristic z at hg
    unfold z at hdiff
    linarith only [hg,hHx,hdiff]
  filter_upwards [hgt,eventually_gt_atTop (0:ℝ)] with t ht ht'
  exact (Real.rpow_lt_rpow_iff hc.le
    (div_pos (speed_pos h hk ht') (h.pos _ ht'.le)).le hp).mp ht

theorem spectral_endpoint
    (hlim : Tendsto (fun s => f s / s^(p-1)) (𝓝[>] 0) (𝓝 (((m:ℝ)*K/p)^p))) :
    Tendsto (fun t => Y t / U t) atTop (𝓝 ((m:ℝ)*K/p)) := by
  have he := characteristic_endpoint h.hm hk h.hp
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro c hc
    rcases le_or_gt c 0 with hle | hgt
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact hle.trans_lt (div_pos (speed_pos h hk ht) (h.pos _ ht.le))
    apply lower_from_gap h hk hgt hlim
    intro x hx
    have hgap := characteristic_left m K (((m:ℝ)*K/p)^p) h.hp
      (show x ∈ Icc 0 ((m:ℝ)*K/p) from ⟨hx.1,hx.2.trans hc.le⟩)
      (right_mem_Icc.mpr he.1.1) (hx.2.trans_lt hc)
    exact he.1.2 ▸ hgap
  intro c hc
  exact upper_at_infinity h hk (Real.rpow_nonneg he.1.1 _) hlim he hc

end
end PLaplace.Hyperbolic
