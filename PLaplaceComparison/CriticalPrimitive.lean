module

public import PLaplaceComparison.Hyperbolic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section


/-! Primitive estimates for an asymptotically exponential source.
The integration base point lies in the region of logarithmic derivative
control. This avoids any requirement on the source at zero. -/

namespace PLaplace.Hyperbolic
open Set Filter Topology

theorem critical_primitive {f : ℝ → ℝ} {α c : ℝ}
    (ha : 0 < α) (hc : 0 < c) (hca : c*α < 1)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hl : Tendsto (fun s => deriv f s / f s) atTop (𝓝 α)) :
    ∃ (J : ℝ → ℝ) (M D : ℝ), 0 < M ∧ 0 < D ∧
      (∀ s > 0, HasDerivAt J (f s) s) ∧
      ∀ s ≥ M, c*f s ≤ J s ∧ J s ≤ D*f s := by
  let D := 2 / α
  have hD : 0 < D := div_pos (by norm_num) ha
  have hcd : c ≤ D := (le_div_iff₀ ha).mpr (by linarith)
  have h1 : α < 1/c := (lt_div_iff₀ hc).mpr (by rwa [mul_comm])
  have h2 : 1/D < α := by
    apply (div_lt_iff₀ hD).mpr
    unfold D
    rw [mul_div_cancel₀ _ ha.ne']
    norm_num
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    ((hl.eventually (lt_mem_nhds h2)).and (hl.eventually (gt_mem_nhds h1))))
  have hm := (hM M le_rfl).1
  let J (s : ℝ) := c*f M + ∫ x in M..s, f x
  have hj (s : ℝ) (hs : 0 < s) : HasDerivAt J (f s) s := by
    have hsub : uIcc M s ⊆ Ioi 0 := fun x hx => (lt_min hm hs).trans_le hx.1
    exact (intervalIntegral.integral_hasDerivAt_right
      (hf.continuousOn.mono hsub).intervalIntegrable
      (hf.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi _ hs)
      (hf.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hs))).const_add (c*f M)
  have hdf (s : ℝ) (hs : 0 < s) : HasDerivAt f (deriv f s) s :=
    ((hf.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hs)).hasDerivAt
  have hb (s : ℝ) (hs : M ≤ s) : c*deriv f s ≤ f s ∧ f s ≤ D*deriv f s := by
    obtain ⟨hs',hlo,hhi⟩ := hM s hs
    have hfs := hpos s hs'
    have hu := (div_lt_div_iff₀ hfs hc).mp hhi
    have hd := (div_lt_div_iff₀ hD hfs).mp hlo
    constructor <;> linarith only [hu,hd]
  have hleft : MonotoneOn (fun s => J s - c*f s) (Ici M) := by
    have hd (s : ℝ) (hs : M ≤ s) :=
      (hj s (hm.trans_le hs)).fun_sub ((hdf s (hm.trans_le hs)).const_mul c)
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact sub_nonneg.mpr (hb x hx').1
  have hright : MonotoneOn (fun s => D*f s - J s) (Ici M) := by
    have hd (s : ℝ) (hs : M ≤ s) :=
      ((hdf s (hm.trans_le hs)).const_mul D).fun_sub (hj s (hm.trans_le hs))
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact sub_nonneg.mpr (hb x hx').2
  refine ⟨J,M,D,hm,hD,hj,?_⟩
  intro s hs
  have he : J M = c*f M := by simp [J]
  have hl' : J M - c*f M ≤ J s - c*f s := hleft le_rfl hs hs
  have hr' : D*f M - J M ≤ D*f s - J s := hright le_rfl hs hs
  rw [he,sub_self] at hl'
  rw [he] at hr'
  exact ⟨sub_nonneg.mp hl',sub_nonneg.mp
    ((sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcd (hpos M hm).le)).trans hr')⟩

end PLaplace.Hyperbolic
