module

public import ContinuationUniform
public import SelectionSource

/-! # Limits of normalized right hand sides with moving cutoffs -/
@[expose] public section
noncomputable section
namespace PLaplace.Selection
open Set Filter Topology Existence Continuation PLaplace.Normal PLaplace.Normal.LocalData

variable {p L β A q : ℝ} {b σ : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ j, TailControl (f j) (σ j) L) (hb : ∀ j, 0 < b j)
    (hσ : Tendsto (fun j => σ j / b j) atTop (𝓝 0))
    (hg : ∀ x > 0, 0 < g x)
    (ht : ∀ s > 0, Tendsto (fun n => normalized (f n) (b n) s) atTop (𝓝 (g s)))

include hb hσ in
theorem below_cutoff {x : ℝ} (hx : 0 < x) :
    ∀ᶠ j in atTop, σ j < b j*x := by
  filter_upwards [hσ.eventually (gt_mem_nhds hx)] with j hj
  rw [mul_comm]
  exact (div_lt_iff₀ (hb j)).mp hj

include h hb hσ hg ht in
theorem limit_growth :
    ∀ x > 0, ∀ y ≥ x, g y / g x ≤ (y/x)^L := by
  intro x hx y hy
  apply le_of_tendsto ((ht y (hx.trans_le hy)).div (ht x hx) (hg x hx).ne')
  filter_upwards [below_cutoff hb hσ hx] with j hj
  exact normalized_dilation (hb j) (h j).hp (h j).scale hj hx hy

include h hb hσ hg ht in
theorem limit_subcritical (hβ : 0 < β) (hβ' : β < q-p) (hA : 1 ≤ A)
    (hpo : ∀ j, ∀ s > σ j, s*f j s ≤ q*(∫ x in (0:ℝ)..s, f j x))
    (hr : ∀ j, ∀ s t, σ j < s → s ≤ t →
      Scale.H (f j) p t / Scale.H (f j) p s ≤ A*(t/s)^β) :
    Subcritical g p q 0 := by
  constructor
  · intro s hs
    have hi := positive_integral_limit (F := fun n => normalized (f n) (b n))
      (fun n => normalized_cont (hb n) (h n).hc)
      (fun n => normalized_mono (hb n) ((h n).hp _ (hb n)) (h n).hm)
      (fun n => normalized_pos (hb n) (h n).hp) ht hs
    exact le_of_tendsto_of_tendsto ((ht s hs).const_mul s) (hi.const_mul q)
      ((below_cutoff hb hσ hs).mono (fun n hn =>
        scale_primitive (hb n) ((h n).hp _ (hb n)) (hpo _ _ hn)))
  refine ⟨β,A,hβ,hβ',hA,?_⟩
  intro s t hs hst
  have ht' := hs.trans_le hst
  have hH (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => Scale.H (normalized (f n) (b n)) p x) atTop (𝓝 (Scale.H g p x)) :=
    (ht x hx).div_const _
  have hp : 0 < Scale.H g p s := div_pos (hg _ hs) (Real.rpow_pos_of_pos hs _)
  apply le_of_tendsto ((hH t ht').div (hH s hs) hp.ne')
  filter_upwards [below_cutoff hb hσ hs] with n hn
  simp only [Pi.div_apply]
  rw [scale_ratio (hb n) ((h n).hp _ (hb n)) hs ht']
  have hi := hr _ _ _ hn (mul_le_mul_of_nonneg_left hst (hb n).le)
  rwa [mul_div_mul_left _ _ (hb n).ne'] at hi

include hb in
theorem normalize_c1 (hf : ∀ j, ContDiffOn ℝ 1 (f j) (Ioi 0)) (j : ℕ) :
    ContDiffOn ℝ 1 (normalized (f j) (b j)) (Ioi 0) :=
  ((hf j).comp (contDiffOn_const.mul contDiffOn_id)
    (fun _ hx => mul_pos (hb j) hx)).div_const _

include h hb hσ in
theorem bound_derivatives (hf : ∀ j, ContDiffOn ℝ 1 (f j) (Ioi 0)) :
    ∀ s > 0, ∀ t > s, ∃ C : ℝ, ∀ n, ∀ y ∈ Icc s t,
      |deriv (normalized (f n) (b n)) y| ≤ C := by
  let F := fun j => normalized (f j) (b j)
  have hm (j : ℕ) : MonotoneOn (F j) (Ici 0) :=
    normalized_mono (hb j) ((h j).hp _ (hb j)) (h j).hm
  have hp (j : ℕ) := normalized_pos (hb j) (h j).hp
  have hcut (a : ℝ) (ha : 0 < a) : ∀ᶠ j in atTop, σ j < b j*a := below_cutoff hb hσ ha
  have hsm : ∀ᶠ j in atTop, σ j < b j := by simpa using hcut 1 one_pos
  have hl (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) :
      ∃ M ≥ 0, ∀ᶠ j in atTop, ∀ x ∈ Icc a c, ∀ y ∈ Icc a c,
        |F j x-F j y| ≤ M*|x-y| := by
    have hc := ha.trans_le hac
    let B := (max c 1)^L
    have hB : 0 ≤ B := Real.rpow_nonneg (hc.le.trans (le_max_left c _)) _
    refine ⟨B*(L/a),mul_nonneg hB (div_nonneg (h 0).hL ha.le),?_⟩
    filter_upwards [hcut a ha,hsm] with j hj hj'
    have hle (x : ℝ) (hx : x ∈ Icc a c) (y : ℝ) (hy : y ∈ Icc a c) (hxy : x ≤ y) :
        |F j y - F j x| ≤ B*(L/a)*|y-x| := by
      have hxp := ha.trans_le hx.1
      have hyp := ha.trans_le hy.1
      rw [abs_of_nonneg (sub_nonneg.mpr (hm j hxp.le hyp.le hxy)),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      have hσx := hj.trans_le (mul_le_mul_of_nonneg_left hx.1 (hb j).le)
      exact ratio_lip_aux (h j).hL ha hx.1 hxy (hp j y hyp)
        ((hm j hyp.le hc.le hy.2).trans (normalized_bound (h j) hj' hc.le))
        (hp j x hxp) (normalized_dilation (hb j) (h j).hp (h j).scale hσx hxp hxy)
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_sub_comm x]
      exact hle x hx y hy hxy
    exact hle y hy x hx hyx
  intro s hs t ht
  obtain ⟨C,hC,hbound⟩ := hl (s/2) (t+1) (half_pos hs) (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  have hfinite (i : ℕ) : ∃ B, ∀ y ∈ Icc s t, ‖deriv (F i) y‖ ≤ B := by
    apply isCompact_Icc.exists_bound_of_continuousOn
    intro y hy
    have hd := (normalize_c1 hb hf i).contDiffAt (Ioi_mem_nhds (hs.trans_le hy.1))
    have he : ContDiffAt ℝ 0 (deriv (F i)) y := part_regularAt (n := 0) hd 1
    exact he.continuousAt.continuousWithinAt
  choose B hB using hfinite
  obtain ⟨D,hD⟩ := ((finite_Iio N).image B).bddAbove
  refine ⟨max C D,?_⟩
  intro n y hy
  rw [← Real.norm_eq_abs]
  rcases lt_or_ge n N with hn|hn
  · exact (hB n y hy).trans ((hD ⟨n,hn,rfl⟩).trans (le_max_right _ _))
  have hy' := Icc_mem_nhds ((half_lt_self hs).trans_le hy.1) (hy.2.trans_lt (lt_add_one t))
  apply le_trans _ (le_max_left C D)
  apply norm_deriv_le_of_lip' hC
  filter_upwards [hy'] with z hz
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact hN n hn _ hz _ (mem_of_mem_nhds hy')

end PLaplace.Selection
end
