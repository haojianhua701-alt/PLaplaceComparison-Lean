module

public import PLaplaceComparison.Stability

@[expose] public section


/-!
# Uniform nonzero shooting speeds near height zero

If the limiting profile has a finite first zero, its speed remains
strictly positive near the zero. Uniform convergence of the speeds on a
fixed interval of heights transfers this bound to each shrinking interval.
-/

namespace PLaplace.Existence
open Set Filter Topology

theorem lower_speed {m : ℕ} {p R : ℝ} {D : ℕ → Problem m p} {d : Problem m p}
    (hlim : Problem.Converges D d) (hl : SourceLip d.f) (hr : 0 < R) (hz : d.U R = 0)
    (hp : ∀ t ∈ Ico 0 R, 0 < d.U t) {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0)) :
    ∃ c > 0, ∀ᶠ n in atTop, ∃ r > 0, (D n).U r = 0 ∧
      (∀ t ∈ Ico 0 r, 0 < (D n).U t) ∧ ∀ s ∈ Icc 0 (w n), c ≤ (D n).speedAt r s := by
  obtain ⟨ρ,_,hρ,_,hconv,_⟩ := hlim.finite_stability hl hr hz hp
  obtain ⟨_,hv,_⟩ := Problem.speedAt_endpoints hr hz hp
  have hb := d.data.hb
  let c := d.speedAt R 0 / 3
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
    (Problem.speedAt_continuous hr hz hp 0 (left_mem_Icc.mpr hb.le)) c hc
  have hfixed := Metric.tendstoUniformlyOn_iff.mp (hconv _ (half_lt_self hb)) c hc
  refine ⟨c,hc,?_⟩
  filter_upwards [hρ,hfixed,hw.eventually (gt_mem_nhds (half_pos hb)),
    hw.eventually (gt_mem_nhds hδ)] with n hn hnear hwn hsmall
  refine ⟨ρ n,hn.1,hn.2.1,hn.2.2,?_⟩
  intro s hs
  have hs' := hs.2.trans_lt hwn
  have h1 := hd (show s ∈ Icc 0 d.b from ⟨hs.1,hs'.le.trans (half_lt_self hb).le⟩)
    (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]; exact hs.2.trans_lt hsmall)
  have h2 := hnear s ⟨hs.1,hs'.le⟩
  rw [Real.dist_eq] at h1 h2
  have h3 := (abs_lt.mp h1).1
  have h4 := (abs_lt.mp h2).2
  unfold c at h3 h4 ⊢
  linarith only [h3,h4]

end PLaplace.Existence
