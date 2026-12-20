module

public import PLaplaceCombined

/-!
# Compactness of sources with varying thresholds

The nonlinearities, the truncation levels and the chosen heights may all
depend on the index. There is no requirement that the heights tend to infinity.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Selection
open Filter Topology Set Existence

variable {L β A p : ℝ}

/-- The power growth bound extends to a positive threshold by continuity.
This converts smallness of the normalized low-source bound into smallness
of the normalized threshold. -/
theorem threshold_bound {σ D b : ℝ} {f : ℝ → ℝ}
    (hp : 1 < p) (hβ : 0 < β) (hA : 1 ≤ A) (hD : 0 ≤ D)
    (h : TailControl f σ L) (hb : σ < b)
    (hlo : ∀ s ∈ Ioc 0 σ, factor f p s ≤ D)
    (hg : ∀ s > σ, s ≤ b → Scale.H f p b / Scale.H f p s ≤ A * (b/s)^β) :
    (σ/b)^β ≤ A * (D/factor f p b)^p := by
  have hb' := h.hz.trans_lt hb
  have hA' := zero_le_one.trans hA
  have hμ : 0 < factor f p b := factor_pos hb' h.hp
  rcases h.hz.eq_or_lt with hz | hs
  · rw [← hz,zero_div,Real.zero_rpow hβ.ne']
    exact mul_nonneg hA' (Real.rpow_nonneg (div_nonneg hD hμ.le) _)
  have hH : 0 < Scale.H f p σ := div_pos (h.hp _ hs) (Real.rpow_pos_of_pos hs _)
  have hC : ContinuousAt (Scale.H f p) σ :=
    (h.hc.continuousAt (Ici_mem_nhds hs)).div
      (Real.continuousAt_rpow_const _ _ (Or.inl hs.ne')) (Real.rpow_pos_of_pos hs _).ne'
  have hleft : ContinuousAt (fun s => Scale.H f p b / Scale.H f p s) σ :=
    continuousAt_const.div hC hH.ne'
  have hright : ContinuousAt (fun s => A * (b/s)^β) σ :=
    continuousAt_const.mul ((continuousAt_const.div continuousAt_id hs.ne').rpow_const
      (Or.inr hβ.le))
  have hx : Scale.H f p b / Scale.H f p σ ≤ A * (b/σ)^β := by
    apply le_of_tendsto_of_tendsto
      (hleft.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi σ)))
      (hright.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs'
    exact hg s hs'.1 hs'.2.le
  have hlow : Scale.H f p σ ≤ D^p := by
    rw [← factor_pow hp hs h.hp]
    exact Real.rpow_le_rpow (factor_pos hs h.hp).le (hlo σ ⟨hs,le_rfl⟩) (zero_lt_one.trans hp).le
  have he : (b/σ)^β = ((σ/b)^β)⁻¹ := by
    rw [← Real.inv_rpow (div_pos hs hb').le, inv_div]
  rw [he, ← div_eq_mul_inv, div_le_div_iff₀ hH (Real.rpow_pos_of_pos (div_pos hs hb') _)] at hx
  rw [Real.div_rpow hD hμ.le, factor_pow hp hb' h.hp, ← mul_div_assoc,
    le_div_iff₀ (show 0 < Scale.H f p b from div_pos (h.hp _ hb') (Real.rpow_pos_of_pos hb' _)),
    mul_comm]
  exact hx.trans (mul_le_mul_of_nonneg_left hlow hA')

variable {f : ℕ → ℝ → ℝ} {σ b D : ℕ → ℝ}

theorem threshold_limit (hp : 1 < p) (hβ : 0 < β) (hA : 1 ≤ A)
    (h : ∀ j, TailControl (f j) (σ j) L) (hb : ∀ j, σ j < b j) (hD : ∀ j, 0 ≤ D j)
    (hlo : ∀ j, ∀ s ∈ Ioc 0 (σ j), factor (f j) p s ≤ D j)
    (hg : ∀ j, ∀ s > σ j, s ≤ b j →
      Scale.H (f j) p (b j) / Scale.H (f j) p s ≤ A * (b j / s)^β)
    (hlim : Tendsto (fun j => D j / factor (f j) p (b j)) atTop (𝓝 0)) :
    Tendsto (fun j => σ j / b j) atTop (𝓝 0) := by
  have hz (j : ℕ) := div_nonneg (h j).hz ((h j).hz.trans (hb j).le)
  have ht := (hlim.rpow_const (p := p) (Or.inr (zero_lt_one.trans hp).le)).const_mul A
  rw [Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero] at ht
  have hs : Tendsto (fun j => (σ j / b j)^β) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun j => Real.rpow_nonneg (hz j) _) (fun j =>
        threshold_bound hp hβ hA (hD j) (h j) (hb j) (hlo j) (hg j))
  have hv := hs.rpow_const (p := β⁻¹) (Or.inr (inv_pos.mpr hβ).le)
  rw [Real.zero_rpow (inv_pos.mpr hβ).ne'] at hv
  exact hv.congr' (.of_forall fun j => Real.rpow_rpow_inv (hz j) hβ.ne')

/-- A single bound for all the normalized nonlinearities above any
chosen level, with no convergence assumption on the original sources. -/
theorem normalized_bound {g : ℝ → ℝ} {q B t : ℝ}
    (h : TailControl g q L) (hB : q < B) (ht : 0 ≤ t) :
    normalized g B t ≤ (max t 1)^L := by
  have hB' := h.hz.trans_lt hB
  have hm := normalized_mono hB' (h.hp _ hB') h.hm
  refine (hm ht (ht.trans (le_max_left t 1)) (le_max_left t 1)).trans ?_
  unfold normalized
  simpa only [mul_div_cancel_left₀ _ hB'.ne'] using
    h.scale B hB (B * max t 1) (le_mul_of_one_le_right hB'.le (le_max_right t 1))

/-- Local uniform convergence in (compactf), with normalization and
positivity of the limit. -/
theorem compact_normalized (h : ∀ j, TailControl (f j) (σ j) L)
    (hb : ∀ j, σ j < b j) (hσ : Tendsto (fun j => σ j / b j) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → ℝ,
      ContinuousOn g (Ici 0) ∧ MonotoneOn g (Ici 0) ∧ SourceLip g ∧
      g 1 = 1 ∧ (∀ x > 0, 0 < g x) ∧
      TendstoLocallyUniformlyOn (fun j => normalized (f (φ j)) (b (φ j))) g atTop (Ioi 0) := by
  let F := fun j => normalized (f j) (b j)
  have hb' (j : ℕ) := (h j).hz.trans_lt (hb j)
  have hm (j : ℕ) : MonotoneOn (F j) (Ici 0) :=
    normalized_mono (hb' j) ((h j).hp _ (hb' j)) (h j).hm
  have hp (j : ℕ) := normalized_pos (hb' j) (h j).hp
  have h1 (j : ℕ) : F j 1 = 1 := by
    simp [F, normalized, ((h j).hp _ (hb' j)).ne']
  have hn (j : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F j x := by
    rcases hx.eq_or_lt with he | hx'
    · subst x
      have h0 : 0 ≤ f j 0 := ge_of_tendsto
        (((h j).hc 0 le_rfl).mono Ioi_subset_Ici_self)
        (eventually_mem_nhdsWithin.mono (fun y hy => ((h j).hp y hy).le))
      simp only [F, normalized, mul_zero]
      exact div_nonneg h0 ((h j).hp _ (hb' j)).le
    exact (hp j _ hx').le
  have hcut (a : ℝ) (ha : 0 < a) : ∀ᶠ j in atTop, σ j < b j * a := by
    filter_upwards [hσ.eventually (gt_mem_nhds ha)] with j hj
    rw [mul_comm]
    exact (div_lt_iff₀ (hb' j)).mp hj
  have hl (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) :
      ∃ M ≥ 0, ∀ᶠ j in atTop, ∀ x ∈ Icc a c, ∀ y ∈ Icc a c,
        |F j x-F j y| ≤ M*|x-y| := by
    have hc := ha.trans_le hac
    let B := (max c 1)^L
    have hB : 0 ≤ B := Real.rpow_nonneg (hc.le.trans (le_max_left c _)) _
    refine ⟨B*(L/a),mul_nonneg hB (div_nonneg (h 0).hL ha.le),?_⟩
    filter_upwards [hcut a ha] with j hj
    have hle (x : ℝ) (hx : x ∈ Icc a c) (y : ℝ) (hy : y ∈ Icc a c) (hxy : x ≤ y) :
        |F j y - F j x| ≤ B*(L/a)*|y-x| := by
      have hxp := ha.trans_le hx.1
      have hyp := ha.trans_le hy.1
      rw [abs_of_nonneg (sub_nonneg.mpr (hm j hxp.le hyp.le hxy)),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      have hσx := hj.trans_le (mul_le_mul_of_nonneg_left hx.1 (hb' j).le)
      exact ratio_lip_aux (h j).hL ha hx.1 hxy (hp j y hyp)
        ((hm j hyp.le hc.le hy.2).trans (normalized_bound (h j) (hb j) hc.le))
        (hp j x hxp) (normalized_dilation (hb' j) (h j).hp (h j).scale hσx hxp hxy)
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_sub_comm x]
      exact hle x hx y hy hxy
    exact hle y hy x hx hyx
  obtain ⟨φ,hφ,g,hc,hmono,hLip,ht⟩ := compact_source F hm hn
    (fun t ht => ⟨_, .of_forall fun j => normalized_bound (h j) (hb j) ht.le⟩) hl
  have hg : g 1 = 1 := tendsto_nhds_unique (ht 1 zero_lt_one)
    (by simp only [h1]; exact tendsto_const_nhds)
  refine ⟨φ,hφ,g,hc,hmono,hLip,hg,?_,Scale.monotone_locally_uniform ?_ ht ?_⟩
  · intro x hx
    rcases le_total 1 x with he | he
    · exact (show 0 < g 1 by rw [hg]; exact zero_lt_one).trans_le
        (hmono (show (0:ℝ) ≤ 1 from zero_le_one) hx.le he)
    have hL := Real.rpow_pos_of_pos (one_div_pos.mpr hx) L
    refine (one_div_pos.mpr hL).trans_le (ge_of_tendsto (ht x hx) ?_)
    filter_upwards [hφ.tendsto_atTop.eventually (hcut x hx)] with j hj
    have hdiv := normalized_dilation (hb' (φ j)) (h (φ j)).hp (h (φ j)).scale hj hx he
    change F (φ j) 1 / F (φ j) x ≤ _ at hdiv
    rw [h1] at hdiv
    exact (div_le_iff₀ hL).mpr (by
      rw [mul_comm]; exact (div_le_iff₀ (hp (φ j) x hx)).mp hdiv)
  · exact fun j => (hm (φ j)).mono Ioi_subset_Ici_self
  exact fun x hx => hc.continuousAt (Ici_mem_nhds hx)

end PLaplace.Selection
