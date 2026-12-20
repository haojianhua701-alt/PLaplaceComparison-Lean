module

public import PLaplaceComparison.FirstZero

@[expose] public section


/-!
# Stability of a finite first zero

The increasing flux yields an estimate from below for the velocity,
uniform in the sequence while the profiles remain positive. A mean
value argument forces the zero to persist. This step uses convergence
on compact intervals of positivity only.
-/

namespace PLaplace.Existence
open Set Filter Topology

variable {m : ℕ} {p R : ℝ} {S f U Y : ℝ → ℝ} {W g u y : ℕ → ℝ → ℝ}

theorem strict_decrease (h : InitialBranch m p S f U Y)
    (hc : ContinuousOn S (Ici 0)) (hs : ∀ t > 0, 0 < S t)
    (hpos : ∀ t ∈ Ico 0 R, 0 < U t) : StrictAntiOn U (Icc 0 R) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (h.cu.mono Icc_subset_Ici_self)
  rw [interior_Icc]
  intro t ht
  rw [(h.du _ ht.1 (fun x hx => hpos x ⟨hx.1,hx.2.trans_lt ht.2⟩)).deriv]
  exact neg_neg_of_pos (h.positive_speed hc hs ht.1
    (fun x hx => hpos x ⟨hx.1,hx.2.trans ht.2⟩))

private theorem crossing_speed_lower_bound (h : InitialBranch m p S f U Y)
    (hc : ContinuousOn S (Ici 0)) (hs : ∀ t > 0, 0 < S t)
    (hm : MonotoneOn S (Ici 0)) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hpos : ∀ t ∈ Icc 0 b, 0 < U t)
    (hsmall : S b ^ m * c ^ (p-1) < S a ^ m * Y a ^ (p-1))
    {t : ℝ} (ht : t ∈ Ioo a b) : c < Y t := by
  have hp := sub_pos.mpr h.hp
  have hf : StrictMonoOn (fun x => S x ^ m * Y x ^ (p - 1)) (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact ((hc.pow m).mul (h.cy.rpow_const
        (fun _ _ => Or.inr hp.le))).mono Icc_subset_Ici_self
    rw [interior_Icc]
    intro r hr
    rw [(h.flux r hr.1 (fun x hx => hpos x ⟨hx.1,hx.2.trans hr.2.le⟩)).deriv]
    exact mul_pos (pow_pos (hs _ hr.1) _) (h.fpos _ (hpos r ⟨hr.1.le,hr.2.le⟩))
  have ht' := ha.trans ht.1
  have hlt := hsmall.trans (hf ⟨ha.le,hab.le⟩ ⟨ht'.le,ht.2.le⟩ ht.1)
  by_contra! hle
  exact (not_le.mpr hlt) (mul_le_mul
    (pow_le_pow_left₀ (hs _ ht').le (hm ht'.le (ha.trans hab).le ht.2.le) _)
    (Real.rpow_le_rpow (h.nonneg _ ht'.le) hle hp.le)
    (Real.rpow_nonneg (h.nonneg _ ht'.le) _) (pow_nonneg (hs _ (ha.trans hab)).le _))

variable (h : InitialBranch m p S f U Y) (hu : ∀ n, InitialBranch m p (W n) (g n) (u n) (y n))
    (hc : ContinuousOn S (Ici 0)) (hs : ∀ t > 0, 0 < S t)
    (hw : ∀ n, ContinuousOn (W n) (Ici 0)) (hp : ∀ n, ∀ t > 0, 0 < W n t)
    (hm : ∀ n, MonotoneOn (W n) (Ici 0))
    (hwlim : ∀ t > 0, Tendsto (fun n => W n t) atTop (𝓝 (S t)))
    (hr : 0 < R) (hz : U R = 0) (hpos : ∀ t ∈ Ico 0 R, 0 < U t)
    (hulim : ∀ t ∈ Ioo 0 R, TendstoUniformlyOn u U atTop (Icc 0 t))
    (hylim : ∀ t ∈ Ioo 0 R, Tendsto (fun n => y n t) atTop (𝓝 (Y t)))

include h hu hc hs hw hp hm hwlim hr hz hpos hulim hylim

private theorem eventual_crossing {b : ℝ} (hb : R < b) :
    ∀ᶠ n in atTop, ¬ ∀ t ∈ Icc 0 b, 0 < u n t := by
  obtain ⟨a,ha,har⟩ := exists_between hr
  have hab := har.trans hb
  have hq := sub_pos.mpr h.hp
  have hy := h.positive_speed hc hs ha (fun t ht => hpos t ⟨ht.1,ht.2.trans har⟩)
  have hf := mul_pos (pow_pos (hs _ ha) m) (Real.rpow_pos_of_pos hy (p-1))
  have hc0 : Continuous (fun c : ℝ => S b ^ m * c ^ (p-1)) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hq.le))
  have hsm : ∀ᶠ c : ℝ in 𝓝[>] 0, S b ^ m * c ^ (p-1) < S a ^ m * Y a ^ (p-1) :=
    (hc0.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.eventually
      (gt_mem_nhds (by simpa [Real.zero_rpow hq.ne'] using hf))
  obtain ⟨c,hsmall,hc'⟩ := (hsm.and self_mem_nhdsWithin).exists
  have hcp : 0 < c := hc'
  have hlim : ∀ᶠ n in atTop, W n b ^ m * c ^ (p-1) < W n a ^ m * y n a ^ (p-1) :=
    (((hwlim b (hr.trans hb)).pow m).mul
      (tendsto_const_nhds (x := c ^ (p-1)))).eventually_lt
      (((hwlim a ha).pow m).mul ((hylim a ⟨ha,har⟩).rpow_const (Or.inl hy.ne'))) hsmall
  have ht : ∀ᶠ t in 𝓝[<] R, U t < c*(b-R) :=
    ((h.cu.continuousAt (Ici_mem_nhds hr)).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by rw [hz]; exact mul_pos hcp (sub_pos.mpr hb)))
  obtain ⟨t,ht',hat,htr⟩ := (ht.and (Ioo_mem_nhdsLT har)).exists
  have ht0 := ha.trans hat
  have htl := (hulim t ⟨ht0,htr⟩).tendsto_at (right_mem_Icc.mpr ht0.le)
  filter_upwards [hlim,htl.eventually (gt_mem_nhds ht')] with n hn hnt
  intro hpos'
  have hd (x : ℝ) (hx : x ∈ Ioo t b) :=
    (hu n).du x (ht0.trans hx.1) (fun s hss => hpos' s ⟨hss.1,hss.2.trans hx.2.le⟩)
  obtain ⟨x,hx,hder⟩ := exists_hasDerivAt_eq_slope (u n) (fun s => -y n s)
    (htr.trans hb) ((hu n).cu.mono (fun s hss => ht0.le.trans hss.1)) hd
  rw [eq_div_iff (sub_pos.mpr (htr.trans hb)).ne'] at hder
  have hx' := crossing_speed_lower_bound (hu n) (hw n) (hp n) (hm n) ha hab hpos' hn
    (show x ∈ Ioo a b from ⟨hat.trans hx.1,hx.2⟩)
  have hmul := mul_lt_mul_of_pos_right hx' (sub_pos.mpr (htr.trans hb))
  have hmul' := mul_lt_mul_of_pos_left (sub_lt_sub_left htr b) hcp
  linarith only [hder,hmul,hmul',hnt,hpos' b (right_mem_Icc.mpr (hr.trans hb).le)]

theorem crossing_stable :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 R) ∧
      ∀ᶠ n in atTop, 0 < ρ n ∧ u n (ρ n) = 0 ∧ ∀ t ∈ Ico 0 (ρ n), 0 < u n t := by
  have hcross := fun b (hb : R < b) =>
    eventual_crossing h hu hc hs hw hp hm hwlim hr hz hpos hulim hylim hb
  have hzero : ∀ᶠ n in atTop,
      ∃ r > 0, u n r = 0 ∧ ∀ t ∈ Ico 0 r, 0 < u n t := by
    filter_upwards [hcross (R+1) (by linarith)] with n hn
    rcases (hu n).alternative (hw n) (hp n) with hrad | ⟨r,hr',he,hp',_⟩
    · exact False.elim (hn (fun t ht => hrad.pos t ht.1))
    exact ⟨r,hr',he,hp'⟩
  let P (n : ℕ) (r : ℝ) := 0 < r ∧ u n r = 0 ∧ ∀ t ∈ Ico 0 r, 0 < u n t
  let ρ (n : ℕ) := Classical.epsilon (P n)
  have hρ : ∀ᶠ n in atTop, P n (ρ n) := hzero.mono (fun _ hn => Classical.epsilon_spec hn)
  refine ⟨ρ,?_,hρ⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t,ht,htr⟩ := exists_between (max_lt hr ha)
    have ht1 : 0 < t := (le_max_left _ _).trans_lt ht
    have ht2 : a < t := (le_max_right _ _).trans_lt ht
    have hmin : 0 < U t := hpos t ⟨ht1.le,htr⟩
    have hmon := strict_decrease h hc hs hpos
    filter_upwards [hρ, Metric.tendstoUniformlyOn_iff.mp (hulim t ⟨ht1,htr⟩) _ hmin] with n hn he
    by_contra! hle
    have he' := he (ρ n) ⟨hn.1.le,hle.trans ht2.le⟩
    rw [Real.dist_eq,hn.2.1,sub_zero] at he'
    exact (not_lt_of_ge ((hmon ⟨hn.1.le,hle.trans ha.le⟩ ⟨ht1.le,htr.le⟩
      (hle.trans_lt ht2)).le.trans (le_abs_self _))) he'
  intro b hb
  obtain ⟨t,ht,ht'⟩ := exists_between hb
  filter_upwards [hρ,hcross t ht] with n hn hnot
  by_contra! hle
  exact hnot (fun s hs' => hn.2.2 s ⟨hs'.1,hs'.2.trans_lt (ht'.trans_le hle)⟩)

end PLaplace.Existence
