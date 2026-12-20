module

public import PLaplaceApplications
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# Extension of a parameter derivative to a terminal radius

The state will be height and energy. A bound for the difference of the
two vector fields suffices here. No derivative of the source at height
zero and no derivative of the terminal radius is required.
-/

namespace PLaplace.Phase.Variation
open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b R L : ℝ} {q : ℝ → ℝ → E}

omit [NormedSpace ℝ E] in
theorem terminal_limit (ha : a < R) (hL : 0 < L)
    (hl : ∀ᶠ x in 𝓝[≠] b, ∀ s ∈ Icc a R, ∀ t ∈ Icc a R, s ≤ t →
      dist (q x t) (q x s) ≤ L * (t-s))
    (h : ∀ t ∈ Ico a R, ∃ v, Tendsto (fun x => q x t) (𝓝[≠] b) (𝓝 v)) :
    ∃ v, Tendsto (fun x => q x R) (𝓝[≠] b) (𝓝 v) := by
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨s,hs,hR⟩ := exists_between
    (max_lt ha (sub_lt_self R (div_pos (div_pos hε (by norm_num : (0:ℝ)<4)) hL)))
  have hd : L * (R-s) < ε/4 := by
    rw [mul_comm,← lt_div_iff₀ hL]
    linarith only [(max_lt_iff.mp hs).2]
  have hsi : s ∈ Ico a R := ⟨(max_lt_iff.mp hs).1.le,hR⟩
  obtain ⟨v,hv⟩ := h s hsi
  have ht : ∀ᶠ x in 𝓝[≠] b, q x R ∈ Metric.ball v (ε/2) := by
    filter_upwards [hl,Metric.tendsto_nhds.mp hv (ε/4) (by positivity)] with x hx hx'
    apply Metric.mem_ball.mpr
    have hb := hx s (Ico_subset_Icc_self hsi) R (right_mem_Icc.mpr ha.le) hR.le
    linarith only [hb,hd,hx',dist_triangle (q x R) (q x s) v]
  refine ⟨Metric.ball v (ε/2),ht,?_⟩
  intro x hx y hy
  have hx' := Metric.mem_ball.mp hx
  have hy' := Metric.mem_ball.mp hy
  linarith only [dist_triangle_right x y v,hx',hy']

omit [NormedSpace ℝ E] in
theorem terminal_continuity (ha : a < R) (hL : 0 < L)
    (hl : ∀ᶠ x in 𝓝[≠] b, ∀ s ∈ Icc a R, ∀ t ∈ Icc a R, s ≤ t →
      dist (q x t) (q x s) ≤ L * (t-s))
    (h : ∀ t ∈ Ico a R, ∃ v, Tendsto (fun x => q x t) (𝓝[≠] b) (𝓝 v)) :
    ∃ V : ℝ → E, ContinuousOn V (Icc a R) ∧
      ∀ t ∈ Icc a R, Tendsto (fun x => q x t) (𝓝[≠] b) (𝓝 (V t)) := by
  have hex (t : ℝ) (ht : t ∈ Icc a R) : ∃ v, Tendsto (fun x => q x t) (𝓝[≠] b) (𝓝 v) := by
    rcases ht.2.eq_or_lt with he|he
    · subst t; exact terminal_limit ha hL hl h
    exact h _ ⟨ht.1,he⟩
  choose! V hV using hex
  have hb' (s : ℝ) (hs : s ∈ Icc a R) (t : ℝ) (ht : t ∈ Icc a R) (hst : s ≤ t) :
      dist (V t) (V s) ≤ L * dist t s := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]
    exact le_of_tendsto ((hV t ht).dist (hV s hs)) (hl.mono fun _ hx => hx _ hs _ ht hst)
  refine ⟨V,?_,hV⟩
  apply LipschitzOnWith.continuousOn (K := ⟨L,hL.le⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rcases le_total t s with he|he
  · exact hb' _ ht _ hs he
  rw [dist_comm,dist_comm s t]
  exact hb' _ hs _ ht he

omit [CompleteSpace E] in
/-- A uniform bound for the derivative in the radius of every
nearby difference quotient, obtained without differentiating the flow. -/
theorem equicontinuity {u v : ℝ → E} {D : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hu : ∀ t ∈ Icc a R, HasDerivAt u (v t) t)
    (hi : ‖u a‖ ≤ D)
    (hd : ∀ t ∈ Ico a R, ‖v t‖ ≤ L * ‖u t‖) :
    ∀ s ∈ Icc a R, ∀ t ∈ Icc a R, s ≤ t →
      dist (u t) (u s) ≤ (L * (D * Real.exp (L*(R-a)))) * (t-s) := by
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun x hx => (hu x hx).continuousAt.continuousWithinAt)
    (fun t ht => (hu t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hi
    (K := L) (ε := 0) (fun x hx => by simpa only [add_zero] using hd x hx)
  intro s hs t ht hst
  rw [dist_eq_norm]
  refine norm_image_sub_le_of_norm_deriv_le_segment' (b := R)
    (fun x hx => (hu x ⟨hs.1.trans hx.1,hx.2⟩).hasDerivWithinAt) ?_ t ⟨hst,ht.2⟩
  intro x hx
  have hx' : x ∈ Ico a R := ⟨hs.1.trans hx.1,hx.2⟩
  have hv := hgr x (Ico_subset_Icc_self hx')
  rw [gronwallBound_ε0] at hv
  exact (hd _ hx').trans (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub hx.2.le (le_refl a))
      hL.le)) hD.le)) hL.le)

end PLaplace.Phase.Variation

namespace PLaplace.Phase.Variation
open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b R L : ℝ} {F G : ℝ → ℝ → E}

/-- Extend the derivative of a family with respect to its parameter.
Only the actual pair of trajectories needs the difference estimate. -/
theorem extend_parameter (ha : a < R) (hL : 0 < L)
    (hg : ∀ᶠ x in 𝓝 b, ∀ t ∈ Icc a R, HasDerivAt (F x) (G x t) t ∧
       ‖G x t - G b t‖ ≤ L * ‖F x t - F b t‖)
    (hd : ∀ t ∈ Ico a R, ∃ v, HasDerivAt (fun x => F x t) v b) :
    ∃ V : ℝ → E, ContinuousOn V (Icc a R) ∧
      ∀ t ∈ Icc a R, HasDerivAt (fun x => F x t) (V t) b := by
  let q := fun x t => (x-b)⁻¹ • (F x t - F b t)
  let w := fun x t => (x-b)⁻¹ • (G x t - G b t)
  have hq (t : ℝ) (ht : t ∈ Ico a R) :
      ∃ v, Tendsto (fun x => q x t) (𝓝[≠] b) (𝓝 v) := by
    obtain ⟨v,hv⟩ := hd t ht
    refine ⟨v,?_⟩
    exact hasDerivAt_iff_tendsto_slope.mp hv
  obtain ⟨v,hv⟩ := hq a (left_mem_Ico.mpr ha)
  have hi := hv.norm.eventually (gt_mem_nhds (lt_add_one ‖v‖))
  have he : ∀ᶠ x in 𝓝[≠] b, ∀ s ∈ Icc a R, ∀ t ∈ Icc a R, s ≤ t →
      dist (q x t) (q x s) ≤ (L * ((‖v‖+1) * Real.exp (L*(R-a)))) * (t-s) := by
    filter_upwards [hi,hg.filter_mono nhdsWithin_le_nhds] with x hx hx'
    apply equicontinuity (v := w x) hL (by positivity)
    · intro t ht
      exact ((hx' t ht).1.sub (hg.self_of_nhds t ht).1).const_smul ((x-b)⁻¹)
    · exact le_of_lt hx
    intro t ht
    dsimp only [q,w]
    rw [norm_smul,norm_smul,mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (hx' t (Ico_subset_Icc_self ht)).2 (norm_nonneg _)
  obtain ⟨V,hc,hv⟩ := terminal_continuity ha (by positivity) he hq
  refine ⟨V,hc,fun t ht => hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  exact hv t ht

end PLaplace.Phase.Variation
