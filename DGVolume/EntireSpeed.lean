module

public import PLaplaceApplications

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

/- The radius lemmas below also apply at the upper endpoint of the height interval. -/
theorem radius_right {s : ℝ} (hs : s ∈ Ioc 0 (U 0))
    (hc : ContinuousOn U (Ici 0)) (hl : Tendsto U atTop (𝓝 0)) :
    0 ≤ radius U s ∧ U (radius U s) = s := by
  obtain ⟨r, hr, hlr⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hl.eventually (gt_mem_nhds hs.1))).exists
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hr (hc.mono Icc_subset_Ici_self)
    (show s ∈ Icc (U r) (U 0) from ⟨hlr.le, hs.2⟩)
  have hi : ∃ t ∈ Ici (0:ℝ), U t = s := ⟨t, ht.1, he⟩
  exact invFunOn_pos hi

theorem radius_zero (hd : StrictAntiOn U (Ici 0)) :
    radius U (U 0) = 0 :=
  hd.injOn (invFunOn_apply_mem le_rfl) le_rfl
    (invFunOn_apply_eq le_rfl)

theorem radius_pos {s : ℝ} (hs : s ∈ Ioo 0 (U 0))
    (hc : ContinuousOn U (Ici 0)) (hl : Tendsto U atTop (𝓝 0)) :
    0 < radius U s := by
  obtain ⟨hn, he⟩ := radius_right (Ioo_subset_Ioc_self hs) hc hl
  exact lt_of_le_of_ne hn (fun h => hs.2.ne (by rw [← h] at he; exact he.symm))

theorem radius_cont (hc : ContinuousOn U (Ici 0)) (hd : StrictAntiOn U (Ici 0))
    (hl : Tendsto U atTop (𝓝 0)) : ContinuousOn (radius U) (Ioc 0 (U 0)) := by
  intro s hs
  obtain ⟨hr, he⟩ := radius_right hs hc hl
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hneg : a < 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hneg.trans_le (radius_right ht hc hl).1
    have hsa : s < U a := by simpa [he] using hd (le_of_not_gt hneg) hr ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsa)] with t ht hta
    obtain ⟨hrt, het⟩ := radius_right ht hc hl
    by_contra! hle
    have := hd.antitoneOn hrt (le_of_not_gt hneg) hle
    rw [het] at this
    exact (not_le_of_gt hta) this
  · intro a ha
    have ha0 := (hr.trans ha.le)
    have has : U a < s := by simpa [he] using hd hr ha0 ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds has)] with t ht hat
    obtain ⟨hrt, het⟩ := radius_right ht hc hl
    by_contra! hle
    have := hd.antitoneOn ha0 hrt hle
    rw [het] at this
    exact (not_le_of_gt hat) this


def speed (U Y : ℝ → ℝ) (s : ℝ) := if s = 0 then 0 else Y (radius U s)

@[simp] theorem speed_zero : speed U Y 0 = 0 := ite_eq_left rfl

theorem speed_value (h : Radial m p (S K) f U Y) (hk : 0 < K)
    {r : ℝ} (hr : 0 ≤ r) : speed U Y (U r) = Y r := by
  have ht : radius U (U r) = r :=
    (decreasing h hk).injOn (invFunOn_apply_mem hr) hr (invFunOn_apply_eq hr)
  rw [speed,ite_eq_right (h.pos _ hr).ne',ht]

theorem speed_cont (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hy : Tendsto Y atTop (𝓝 0)) : ContinuousOn (speed U Y) (Icc 0 (U 0)) := by
  have hd := decreasing h hk
  have ht := tendsto_zero h hk
  intro s hs
  rcases hs.1.eq_or_lt with he|hpos
  · subst s
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hy ε hε)
    let r := max 0 N
    have hr : 0 ≤ r := le_max_left _ _
    refine ⟨U r,h.pos r hr,?_⟩
    intro y hY hd'
    rw [speed_zero]
    rcases hY.1.eq_or_lt with hz | hpos
    · rw [← hz,speed_zero,dist_self]
      exact hε
    obtain ⟨R0,hR⟩ := radius_right ⟨hpos,hY.2⟩ h.cu ht
    have hlt : U (radius U y) < U r := by
      rw [hR]
      rwa [Real.dist_eq,sub_zero,abs_of_pos hpos] at hd'
    have hr' : r < radius U y := by
      by_contra! hle
      exact hlt.not_ge (hd.antitoneOn R0 hr hle)
    rw [speed,ite_eq_right hpos.ne']
    exact hN _ ((le_max_right _ _).trans hr'.le)
  · have hp : s ∈ Ioc 0 (U 0) := ⟨hpos,hs.2⟩
    have hc := h.cy.comp (radius_cont h.cu hd ht) (fun _ hi => (radius_right hi h.cu ht).1)
    have hi : ContinuousOn (speed U Y) (Ioc 0 (U 0)) := by
      apply hc.congr
      exact fun _ hz => ite_eq_right hz.1.ne'
    apply (hi s hp).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds hpos)] with y h1 h2
    exact ⟨h2,h1.2⟩

end PLaplace.Phase.Slide
end
