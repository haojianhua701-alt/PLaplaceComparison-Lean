module

public import PLaplaceComparison.TrialSpeed
public import PLaplaceComparison.IntegralLimit
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section


/-!
# Stability of the integrated speed at a moving radius

The sources need converge only strictly before the limiting radius.
This includes the limit of a first zero, where the endpoint values
of the nonlinearities may vary. At the pole, the bound for the
quotient of flux by area avoids dividing by the limiting area.
-/

namespace PLaplace.Existence
open Set Filter Topology MeasureTheory

theorem moving_integral {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {R r A : ℝ} {x : ℕ → ℝ}
    (hr : r ∈ Icc 0 R) (hx : ∀ n, x n ∈ Icc 0 R) (hxlim : Tendsto x atTop (𝓝 r))
    (hc : ∀ n, ContinuousOn (F n) (Ici 0))
    (hb : ∀ n, ∀ t ∈ Icc 0 R, |F n t| ≤ A)
    (ht : ∀ t ∈ Ico 0 r, Tendsto (fun n => F n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => ∫ t in (0:ℝ)..x n, F n t) atTop (𝓝 (∫ t in (0:ℝ)..r, g t)) := by
  have hfix : Tendsto (fun n => ∫ t in (0:ℝ)..r, F n t) atTop
      (𝓝 (∫ t in (0:ℝ)..r, g t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => A)
    · apply Eventually.of_forall
      intro n
      have hh : ContinuousOn (F n) (uIcc 0 r) := by
        rw [uIcc_of_le hr.1]
        exact (hc n).mono Icc_subset_Ici_self
      exact (intervalIntegrable_iff.mp hh.intervalIntegrable).aestronglyMeasurable
    · apply Eventually.of_forall
      intro n
      filter_upwards with t h
      rw [uIoc_of_le hr.1] at h
      rw [Real.norm_eq_abs]
      exact hb n t ⟨h.1.le,h.2.trans hr.2⟩
    · exact intervalIntegrable_const
    have hne : ∀ᵐ t : ℝ, t ≠ r := by simp [ae_iff]
    filter_upwards [hne] with t hne' h
    rw [uIoc_of_le hr.1] at h
    exact ht t ⟨h.1.le,lt_of_le_of_ne h.2 hne'⟩
  have heq (n : ℕ) (y : ℝ) (hy : 0 ≤ y) :
      height 0 (F n) y = -(∫ t in (0:ℝ)..y, F n t) := by
    unfold height
    rw [zero_sub]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hy]
    intro t ht'
    simp only [max_eq_left ht'.1]
  have hl (n : ℕ) : |(∫ t in (0:ℝ)..x n, F n t) - (∫ t in (0:ℝ)..r, F n t)| ≤
      A * |x n - r| := by
    have h := height_lip (hc n) 0 (hb n) _ (hx n) r hr
    rw [heq n _ (hx n).1,heq n _ hr.1,neg_sub_neg,abs_sub_comm] at h
    exact h
  have hlim : Tendsto (fun n => A * |x n - r|) atTop (𝓝 0) := by
    simpa using ((hxlim.sub (tendsto_const_nhds (x := r))).abs.const_mul A)
  have hdiff : Tendsto (fun n => (∫ t in (0:ℝ)..x n, F n t) - (∫ t in (0:ℝ)..r, F n t))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim.neg) hlim
    · intro n
      exact (abs_le.mp (hl n)).1
    intro n
    exact (abs_le.mp (hl n)).2
  simpa only [sub_add_cancel,zero_add] using hdiff.add hfix

theorem moving_speed {m : ℕ} {p R B r : ℝ} {S g : ℝ → ℝ} {W G : ℕ → ℝ → ℝ}
    {x : ℕ → ℝ} (hp : 1 < p) (hr : r ∈ Icc 0 R) (hx : ∀ n, x n ∈ Icc 0 R)
    (hxlim : Tendsto x atTop (𝓝 r)) (hW : ∀ n, ContinuousOn (W n) (Ici 0))
    (hWpos : ∀ n, ∀ t > 0, 0 < W n t) (hWmono : ∀ n, MonotoneOn (W n) (Ici 0))
    (hW0 : ∀ n, W n 0 = 0) (hs : ∀ t > 0, 0 < S t)
    (hlim : ∀ t ∈ Icc 0 R, Tendsto (fun n => W n t) atTop (𝓝 (S t)))
    (hlimx : Tendsto (fun n => W n (x n)) atTop (𝓝 (S r)))
    (hg : ∀ n, ContinuousOn (G n) (Ici 0)) (hb : ∀ n, ∀ t ≥ 0, G n t ∈ Icc 0 B)
    (hgg : ∀ t ∈ Ico 0 r, Tendsto (fun n => G n t) atTop (𝓝 (g t))) :
    Tendsto (fun n => speed m p (W n) (G n) (x n)) atTop (𝓝 (speed m p S g r)) := by
  have hq := inv_pos.mpr (sub_pos.mpr hp)
  rcases hr.1.eq_or_lt with h | h
  · subst r
    have hzero : speed m p S g 0 = 0 := by simp [speed,Real.zero_rpow hq.ne']
    rw [hzero]
    have ht : Tendsto (fun n => (x n * B)^((p-1)⁻¹)) atTop (𝓝 0) := by
      simpa only [zero_mul,Real.zero_rpow hq.ne'] using
        (hxlim.mul_const B).rpow_const (Or.inr hq.le)
    have hz (n : ℕ) := (speed_spec (m := m) hp (hW n) (hWpos n) (hWmono n) (hg n)
      (hb n)).2.2.1 (x n) (hx n).1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (hz n).1) (fun n => (hz n).2)
  have hR := hr.1.trans hr.2
  obtain ⟨D,hD⟩ := (hlim R ⟨hR,le_rfl⟩).bddAbove_range
  have hF (n : ℕ) : ContinuousOn (fun t => W n t ^ m * G n t) (Ici 0) :=
    ((hW n).pow m).mul (hg n)
  have hB (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 R) : |W n t ^ m * G n t| ≤ D ^ m * B := by
    have hu : 0 ≤ W n t := by
      rw [← hW0 n]
      exact hWmono n le_rfl ht.1 ht.1
    have hv : W n t ≤ D := (hWmono n ht.1 hR ht.2).trans (hD ⟨n,rfl⟩)
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hu m) (hb _ _ ht.1).1)]
    exact mul_le_mul (pow_le_pow_left₀ hu hv _) (hb n t ht.1).2 (hb n t ht.1).1
      (pow_nonneg (hu.trans hv) m)
  have ht (t : ℝ) (ht : t ∈ Ico 0 r) :
      Tendsto (fun n => W n t ^ m * G n t) atTop (𝓝 (S t ^ m * g t)) :=
    ((hlim t ⟨ht.1,ht.2.le.trans hr.2⟩).pow m).mul (hgg _ ht)
  have hi := moving_integral (g := fun t => S t ^ m * g t) hr hx hxlim hF hB ht
  exact (hi.div (hlimx.pow m) (pow_pos (hs r h) m).ne').rpow_const (Or.inr hq.le)

end PLaplace.Existence
