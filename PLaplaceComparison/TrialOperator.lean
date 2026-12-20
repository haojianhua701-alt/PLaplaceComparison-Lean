module

public import PLaplaceComparison.TrialSpeed
public import PLaplaceComparison.IntegralLimit

@[expose] public section


/-! Bounded extensions of the source and the radial integral operator. -/
namespace PLaplace.Existence
open Set Filter Topology
noncomputable section

def clip (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (min (max x 0) b)

theorem clip_cont {b : ℝ} {f : ℝ → ℝ} (hb : 0 < b) (hf : ContinuousOn f (Ici 0)) :
    Continuous (clip b f) :=
  hf.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
    (fun _ => le_min (le_max_right _ _) hb.le)

theorem clip_bounds {b : ℝ} {f : ℝ → ℝ} (hb : 0 < b) (hf : ContinuousOn f (Ici 0))
    (hfpos : ∀ x > 0, 0 < f x) (hm : MonotoneOn f (Ici 0)) (x : ℝ) :
    clip b f x ∈ Icc 0 (f b) := by
  have hn : 0 ≤ f 0 := by
    have h := (hf 0 le_rfl).mono Ioi_subset_Ici_self
    exact ge_of_tendsto h (eventually_mem_nhdsWithin.mono (fun t ht => (hfpos t ht).le))
  have hi : 0 ≤ min (max x 0) b := le_min (le_max_right _ _) hb.le
  exact ⟨hn.trans (hm le_rfl hi hi), hm hi hb.le (min_le_right _ _)⟩

theorem clip_eq {x b : ℝ} {f : ℝ → ℝ} (hx : x ∈ Icc 0 b) : clip b f x = f x := by
  simp only [clip,max_eq_left hx.1,min_eq_left hx.2]

def trial (m : ℕ) (p b : ℝ) (S g U : ℝ → ℝ) :=
  height b (speed m p S (g ∘ U))

variable {m : ℕ} {p b B : ℝ} {S g U : ℝ → ℝ}
    (hp : 1 < p) (hc : ContinuousOn S (Ici 0)) (hs : ∀ t > 0, 0 < S t)
    (hm : MonotoneOn S (Ici 0)) (hg : Continuous g) (hgB : ∀ t, g t ∈ Icc 0 B)
include hp hc hs hm hg hgB

theorem speed_bound (m : ℕ) (hU : ContinuousOn U (Ici 0)) {R : ℝ}
    (t : ℝ) (ht : t ∈ Icc 0 R) :
    |speed m p S (g ∘ U) t| ≤ (R*B)^((p-1)⁻¹) := by
  have hB := (hgB 0).1.trans (hgB 0).2
  have hh := (speed_spec (m := m) hp hc hs hm (hg.comp_continuousOn hU)
    (fun t _ => hgB (U t))).2.2.1 t ht.1
  rw [abs_of_nonneg hh.1]
  exact hh.2.trans (Real.rpow_le_rpow (mul_nonneg ht.1 hB)
    (mul_le_mul_of_nonneg_right ht.2 hB) (inv_nonneg.mpr (sub_nonneg.mpr hp.le)))

theorem trial_lip (m : ℕ) (b : ℝ) (hU : ContinuousOn U (Ici 0)) {R : ℝ} :
    ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |trial m p b S g U x - trial m p b S g U y| ≤
      (R*B)^((p-1)⁻¹) * |x-y| :=
  height_lip (speed_spec hp hc hs hm (hg.comp_continuousOn hU)
    (fun t _ => hgB (U t))).1 b (speed_bound hp hc hs hm hg hgB m hU)

theorem trial_limit (m : ℕ) (b : ℝ) (hz : S 0 = 0)
    (u : ℕ → ℝ → ℝ) (huc : ∀ n, ContinuousOn (u n) (Ici 0))
    (hu : ∀ t ≥ 0, Tendsto (fun n => u n t) atTop (𝓝 (U t)))
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => trial m p b S g (u n) t) atTop (𝓝 (trial m p b S g U t)) := by
  have hB := (hgB 0).1.trans (hgB 0).2
  have hS (x : ℝ) (hx : 0 ≤ x) : 0 ≤ S x := hz.ge.trans (hm le_rfl hx hx)
  have hy (r : ℝ) (hr : 0 ≤ r) :
      Tendsto (fun n => speed m p S (g ∘ u n) r) atTop (𝓝 (speed m p S (g ∘ U) r)) := by
    have hlim : Tendsto (fun n => ∫ x in (0:ℝ)..r, S x ^ m * g (u n x)) atTop
        (𝓝 (∫ x in (0:ℝ)..r, S x ^ m * g (U x))) := by
      apply bounded_integral_limit (A := S r ^ m * B) hr
      · exact fun n => (hc.pow m).mul (hg.comp_continuousOn (huc n))
      · intro n x hx
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg (hS _ hx.1) _) (hgB _).1)]
        exact mul_le_mul (pow_le_pow_left₀ (hS _ hx.1) (hm hx.1 hr hx.2) _)
          (hgB _).2 (hgB _).1 (pow_nonneg (hS _ hr) _)
      exact fun x hx => tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp (hu _ hx.1))
    exact (hlim.div_const (S r ^ m)).rpow_const (Or.inr (inv_nonneg.mpr (sub_nonneg.mpr hp.le)))
  apply tendsto_const_nhds.sub
  apply bounded_integral_limit (A := (t*B)^((p-1)⁻¹)) ht
  · intro n
    have hh := (speed_spec (m := m) hp hc hs hm (hg.comp_continuousOn (huc n))
      (fun x _ => hgB (u n x))).1
    exact (hh.comp_continuous (continuous_id.max continuous_const)
      (fun x => le_max_right x 0)).continuousOn
  · intro n x hx
    rw [max_eq_left hx.1]
    exact speed_bound hp hc hs hm hg hgB m (huc n) x hx
  exact fun x _ => hy _ (le_max_right x 0)

omit hp hc hs hm hg hgB in
theorem trial_local (m : ℕ) (p b : ℝ) (S g U V : ℝ → ℝ) (r : ℝ) (_hr : 0 ≤ r)
    (he : EqOn U V (Icc 0 r)) :
    EqOn (trial m p b S g U) (trial m p b S g V) (Icc 0 r) := by
  intro t ht
  unfold trial height
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro x hx
  simp only [max_eq_left hx.1]
  exact speed_congr hx.1 (fun z hz => congrArg g (he ⟨hz.1,hz.2.trans (hx.2.trans ht.2)⟩))

end
end PLaplace.Existence
