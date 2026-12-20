module

public import PLaplaceComparison.Radial
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


/-! Integration on the positive half-line and convergence on finite intervals. -/
namespace PLaplace.Existence
open Set Filter Topology MeasureTheory
noncomputable section

theorem bounded_integral_limit {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {r A : ℝ}
    (hr : 0 ≤ r) (hc : ∀ n, ContinuousOn (F n) (Ici 0))
    (hb : ∀ n, ∀ t ∈ Icc 0 r, |F n t| ≤ A)
    (ht : ∀ t ∈ Icc 0 r, Tendsto (fun n => F n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => ∫ t in (0:ℝ)..r, F n t) atTop (𝓝 (∫ t in (0:ℝ)..r, g t)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A)
  · apply Eventually.of_forall
    intro n
    have hh : ContinuousOn (F n) (uIcc 0 r) := by
      rw [uIcc_of_le hr]
      exact (hc n).mono Icc_subset_Ici_self
    exact (intervalIntegrable_iff.mp hh.intervalIntegrable).aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    filter_upwards with t h
    rw [uIoc_of_le hr] at h
    rw [Real.norm_eq_abs]
    exact hb n t ⟨h.1.le,h.2⟩
  · exact intervalIntegrable_const
  filter_upwards with t h
  rw [uIoc_of_le hr] at h
  exact ht t ⟨h.1.le,h.2⟩

def height (b : ℝ) (Y : ℝ → ℝ) (r : ℝ) :=
  b - ∫ x in (0:ℝ)..r, Y (max x 0)

variable {Y : ℝ → ℝ} {r R L b : ℝ}

theorem height_deriv (hc : ContinuousOn Y (Ici 0)) (b r : ℝ) :
    HasDerivAt (height b Y) (-Y (max r 0)) r := by
  have h : Continuous (fun t => Y (max t 0)) :=
    hc.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right x 0)
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 r)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_sub b

theorem height_cont (hc : ContinuousOn Y (Ici 0)) (b : ℝ) :
    Continuous (height b Y) :=
  continuous_iff_continuousAt.mpr (fun x => (height_deriv hc b x).continuousAt)

theorem height_lip (hc : ContinuousOn Y (Ici 0)) (b : ℝ)
    (hb : ∀ t ∈ Icc 0 R, |Y t| ≤ L) :
    ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |height b Y x - height b Y y| ≤ L*|x-y| := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ R) (hxy : x < y) :
      |height b Y y - height b Y x| ≤ L*|y-x| := by
    obtain ⟨t,ht,hm⟩ := exists_hasDerivAt_eq_slope (height b Y)
      (fun z => -Y (max z 0)) hxy (height_cont hc b).continuousOn
        (fun z _ => height_deriv hc b z)
    have ht' : t ∈ Icc 0 R := ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩
    rw [max_eq_left ht'.1, eq_div_iff (sub_pos.mpr hxy).ne'] at hm
    rw [← hm, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (hb t ht') (abs_nonneg _)
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rw [abs_sub_comm, abs_sub_comm x]
    exact h x y hx.1 hy.2 hxy
  · simp [hxy]
  exact h y x hy.1 hx.2 hxy

theorem height_le (hc : ContinuousOn Y (Ici 0)) (hy : ∀ r ≥ 0, 0 ≤ Y r)
    (b : ℝ) (hr : 0 ≤ r) : height b Y r ≤ b := by
  have hm : Antitone (height b Y) := antitone_of_deriv_nonpos
    (fun x => (height_deriv hc b x).differentiableAt)
    (fun x => by rw [(height_deriv hc b x).deriv]; exact neg_nonpos.mpr (hy _ (le_max_right _ _)))
  simpa only [height,intervalIntegral.integral_same,sub_zero] using hm hr

end
end PLaplace.Existence
