module

public import PLaplaceComparison.TrialOperator
public import PLaplaceComparison.Volterra
public import PLaplaceComparison.FirstZero

@[expose] public section


/-!
# Existence for the singular radial initial value problem

An extension of f that is constant outside [0,b] gives a global fixed
point. On the interval of positivity the upper cutoff is inactive by
the sign of the integrated speed. Every initial height is allowed.
-/

namespace PLaplace.Existence
open Set Filter Topology
noncomputable section

variable {m : ℕ} {p b : ℝ} {S f U : ℝ → ℝ}

/-- This records only assumptions on the weight and source. -/
structure Data (m : ℕ) (p b : ℝ) (S f : ℝ → ℝ) : Prop where
  dim : 0 < m
  hp : 1 < p
  hb : 0 < b
  hc : ContinuousOn S (Ici 0)
  hz : S 0 = 0
  hs : ∀ t > 0, 0 < S t
  hm : MonotoneOn S (Ici 0)
  hf : ContinuousOn f (Ici 0)
  hfpos : ∀ x > 0, 0 < f x
  hfm : MonotoneOn f (Ici 0)

def velocity (m : ℕ) (p b : ℝ) (S f U : ℝ → ℝ) :=
  speed m p S (clip b f ∘ U)

theorem Data.solve (d : Data m p b S f) :
    ∃ U : ℝ → ℝ, ContinuousOn U (Ici 0) ∧ U 0 = b ∧
      ∀ t ≥ 0, U t = trial m p b S (clip b f) U t := by
  have hg := clip_cont d.hb d.hf
  have hB := clip_bounds d.hb d.hf d.hfpos d.hfm
  apply volterra
  · intro V hv
    exact (height_cont (speed_spec d.hp d.hc d.hs d.hm (hg.comp_continuousOn hv)
      (fun t _ => hB (V t))).1 b).continuousOn
  · intro V _
    simp [trial,height]
  · exact fun V W _ _ r hr => trial_local m p b S (clip b f) V W r hr
  · intro R hR
    have hfb := d.hfpos _ d.hb
    exact ⟨(R * f b)^((p-1)⁻¹), by positivity, fun _ hv =>
      trial_lip d.hp d.hc d.hs d.hm hg hB m b hv⟩
  exact fun u _ huc _ hu => trial_limit d.hp d.hc d.hs d.hm hg hB m b d.hz u huc hu

theorem positive_near (hc : ContinuousOn U (Ici 0)) {r : ℝ}
    (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    ∀ᶠ x in 𝓝 r, 0 < x ∧ ∀ t ∈ Icc 0 x, 0 < U t := by
  have h := (hc.continuousAt (Ici_mem_nhds hr)).eventually
    (lt_mem_nhds (hu r (right_mem_Icc.mpr hr.le)))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [lt_mem_nhds hr,gt_mem_nhds (show r < r+ε by linarith)] with x hx hx'
  refine ⟨hx, fun t ht => ?_⟩
  rcases le_or_gt t r with htr | htr
  · exact hu t ⟨ht.1,htr⟩
  exact he (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr htr)]; linarith [ht.2])

theorem Data.branch (d : Data m p b S f) (hu : ContinuousOn U (Ici 0))
    (h0 : U 0 = b)
    (he : ∀ t ≥ 0, (∀ x ∈ Icc 0 t, 0 < U x) →
      U t = trial m p b S (clip b f) U t) :
    InitialBranch m p S f U (velocity m p b S f U) := by
  have hg := clip_cont d.hb d.hf
  have hB := clip_bounds d.hb d.hf d.hfpos d.hfm
  obtain ⟨hy,hpole,hbound,hflux⟩ := speed_spec (m := m) d.hp d.hc d.hs d.hm
    (hg.comp_continuousOn hu) (fun t _ => hB (U t))
  have hn (r : ℝ) (hr : 0 ≤ r) := (hbound r hr).1
  refine ⟨d.dim,d.hp,h0.symm ▸ d.hb,hn,hpole,hu,hy,?_,?_,d.hfpos,
    d.hfm.mono Ioi_subset_Ici_self,d.hf.mono Ioi_subset_Ici_self⟩
  · intro r hr hp
    have hd := height_deriv hy b r
    rw [max_eq_left hr.le] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [positive_near hu hr hp] with x hx
    exact he x hx.1.le hx.2
  intro r hr hp
  have hle : U r ≤ b := (he r hr.le hp).le.trans (height_le hy hn b hr.le)
  have h := hflux r hr
  rw [Function.comp_apply,clip_eq ⟨(hp _ (right_mem_Icc.mpr hr.le)).le,hle⟩] at h
  exact h

theorem Data.exists_branch (d : Data m p b S f) :
    ∃ U Y, U 0 = b ∧ InitialBranch m p S f U Y := by
  obtain ⟨U,hu,h0,he⟩ := d.solve
  exact ⟨U,_,h0,d.branch hu h0 (fun t ht _ => he t ht)⟩

end
end PLaplace.Existence
