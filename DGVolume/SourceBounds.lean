module

public import LocalSource
public import LocalDropCover

/-! # Local estimate, global growth obstruction and boundedness -/

@[expose] public section
noncomputable section
namespace PLaplace.Selection
open Set Filter Topology Metric PLaplace.Existence

universe v
variable {m : ℕ} {p χ C a b L A₀ β σ K l : ℝ}
    {X : Type v} [MetricSpace X] {u G : X → ℝ} {f : ℝ → ℝ}

theorem local_comparison (hm : 0 < m) (hp : 1 < p) (hχ : 1 < χ)
    (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hA : 1 ≤ A₀) (L : ℝ)
    (hsub : p < (m:ℝ)+1 → β < ((m:ℝ)+1)*p/((m:ℝ)+1-p)-p)
    (hforms : BallForms.{v} m p) :
    ∃ P > 0, LocalEstimate.{v} m p χ C a b L A₀ β P := by
  obtain ⟨Q,hQ,hest⟩ := proposition_3_10 hm hp hχ hC ha hb hβ hA L hsub hforms
  exact hest.local_estimate hp hχ hC ha hb hQ

theorem liouville [Nonempty X] (hm : 0 < m) (hp : 1 < p) (hχ : 1 < χ)
    (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hβ : 0 < β) (hA : 1 ≤ A₀)
    (hsub : p < (m:ℝ)+1 → β < ((m:ℝ)+1)*p/((m:ℝ)+1-p)-p)
    (hforms : BallForms.{v} m p)
    (h : ManifoldData m p χ C a b 0 u G f univ)
    (ht : TailControl f 0 L) (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hratio : ∀ s > 0, ∀ t ≥ s, Scale.H f p t / Scale.H f p s ≤ A₀ * (t/s)^β)
    (hpoho : p < (m:ℝ)+1 → ∀ s > 0,
      s*f s ≤ (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ z in (0:ℝ)..s, f z)) : False := by
  obtain ⟨_,_,hest⟩ := proposition_3_10 hm hp hχ hC ha hb hβ hA L hsub hforms
  exact hest.no_entire h ht hf hratio hpoho

theorem low_bound (hp : 1 < p) (hpos : ∀ s > 0, 0 < f s) (hmon : MonotoneOn f (Ici 0))
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l)) (σ : ℝ) :
    ∃ D ≥ 0, ∀ s ∈ Ioc 0 σ, factor f p s ≤ D := by
  obtain ⟨ε,hε,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlim.eventually
    (gt_mem_nhds (lt_add_one l)))
  let B := max (l+1) (f σ / ε^(p-1))
  refine ⟨B^(p⁻¹),?_,?_⟩
  · by_cases hσ : 0 < σ
    · exact Real.rpow_nonneg (le_trans (div_nonneg (hpos _ hσ).le
        (Real.rpow_nonneg hε.le _)) (le_max_right _ _)) _
    have hl : 0 ≤ l := ge_of_tendsto hlim
      (eventually_mem_nhdsWithin.mono fun x hx =>
        (div_pos (hpos x hx) (Real.rpow_pos_of_pos hx (p-1))).le)
    exact Real.rpow_nonneg ((by linarith : 0 ≤ l+1).trans (le_max_left _ _)) _
  intro s hs
  apply Real.rpow_le_rpow (show 0 ≤ Scale.H f p s from
    (div_pos (hpos s hs.1) (Real.rpow_pos_of_pos hs.1 _)).le) _ (by positivity)
  rcases lt_or_ge s ε with h|h
  · have hh : Scale.H f p s < l+1 := hsmall ⟨hs.1,h⟩
    exact hh.le.trans (le_max_left _ _)
  exact (div_le_div₀ (hpos _ (hs.1.trans_le hs.2)).le
    (hmon hs.1.le (hs.1.le.trans hs.2) hs.2) (Real.rpow_pos_of_pos hε _)
    (Real.rpow_le_rpow hε.le h (sub_nonneg.mpr hp.le))).trans (le_max_right _ _)

theorem tail_ratio (hp : 1 < p) (h : TailControl f σ L) :
    ∀ s > σ, ∀ t ≥ s, Scale.H f p t / Scale.H f p s ≤ 1 * (t/s)^(L+1) := by
  intro s hs t ht
  have hs' := h.hz.trans_lt hs
  have ht' := hs'.trans_le ht
  rw [one_mul,Scale.H,Scale.H,div_div_div_comm,← Real.div_rpow ht'.le hs'.le]
  have h1 : 1 ≤ t / s := (one_le_div hs').mpr ht
  apply le_trans (div_le_self (div_nonneg (h.hp _ ht').le (h.hp _ hs').le)
    (Real.one_le_rpow h1 (sub_nonneg.mpr hp.le)))
  exact (h.scale s hs t ht).trans (Real.rpow_le_rpow_of_exponent_le h1 (le_add_of_nonneg_right zero_le_one))

/-- Derive boundedness without an a priori estimate on the solution.
This covers the polynomial growth hypothesis, also at p = n. -/
theorem bounded_from_source (hm : 0 < m) (hp : 1 < p) (hχ : 1 < χ)
    (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hforms : BallForms.{v} m p)
    (h : ManifoldData m p χ C a b K u G f univ) (hK : 0 ≤ K)
    (hc : ContinuousOn f (Ici 0)) (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (hmon : MonotoneOn f (Ici 0))
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (htop : Tendsto (Scale.H f p) atTop atTop)
    (hσ : 0 ≤ σ) (hd : ∀ s > σ, s * deriv f s ≤ L * f s)
    (hsub : p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ) :
    BddAbove (range u) := by
  have ht : TailControl f σ (max L 0) := by
    refine ⟨hσ,le_max_right _ _,hc,hpos,hmon,Hyperbolic.sourceLip_of_c2 hf,?_⟩
    apply dilation_of_derivative hσ hpos
    · intro x hx
      exact (hf.contDiffAt (Ioi_mem_nhds (hσ.trans_lt hx))).differentiableAt (by norm_num)
    exact fun x hx => (hd _ hx).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (hpos _ (hσ.trans_lt hx)).le)
  obtain ⟨D,hD,hlo⟩ := low_bound hp hpos hmon hlim σ
  have hf' : ContDiffOn ℝ 1 f (Ioi 0) := hf.of_le (by norm_num)
  by_cases hpn : p < (m:ℝ)+1
  · obtain ⟨hpo,β',A,hβ,hβ',hA,hr⟩ := hsub hpn
    obtain ⟨_,hQ,hest⟩ := proposition_3_10 hm hp hχ hC ha hb hβ hA (max L 0)
      (fun _ => hβ') hforms
    exact (hest.global_gradient hp hχ hC ha hb hQ h ht hf' hK hD hlo
      (fun s hs t ht' => hr _ _ hs ht') (fun _ => hpo) htop).1
  obtain ⟨_,hQ,hest⟩ := proposition_3_10 hm hp hχ hC ha hb
    (show 0 < max L 0 + 1 by linarith [le_max_right L 0]) (le_refl 1) (max L 0)
    (fun hh => (hpn hh).elim) hforms
  exact (hest.global_gradient hp hχ hC ha hb hQ h ht hf' hK hD hlo (tail_ratio hp ht)
    (fun hh => (hpn hh).elim) htop).1

end PLaplace.Selection
end
