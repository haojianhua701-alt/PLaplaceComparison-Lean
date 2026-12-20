module

public import PLaplaceComparison.Phase

@[expose] public section


/-!
# The best constant on a hyperbolic radial branch

We compute the actual ratio of the gradient power to the potential
increment at the pole. For every smaller coefficient the bound fails
throughout a punctured neighborhood of the pole.
-/

namespace PLaplace.Hyperbolic

open Set Filter Topology Flux Phase
noncomputable section

variable {m : ℕ} {p K : ℝ} {f U Y : ℝ → ℝ}
  (h : Radial m p (S K) f U Y) (hk : 0 < K)

include h hk

/-- Mean value of the source on the height interval. -/
theorem potential_mean :
    Tendsto (fun r => (∫ s in U r..U 0, f s) / (U 0 - U r)) (𝓝[>] 0)
      (𝓝 (f (U 0))) := by
  have hu : Tendsto U (𝓝[>] 0) (𝓝[≠] (U 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((h.cu 0 le_rfl).mono Ioi_subset_Ici_self).tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (decreasing h hk le_rfl (Ioi_subset_Ici_self hr) hr).ne
  have hd := potential_deriv h (h.pos 0 le_rfl)
  have hlim := ((hasDerivAt_iff_tendsto_slope.mp hd).comp hu).neg
  rw [neg_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards with r
  dsimp only [Function.comp_apply]
  rw [slope_def_field, intervalIntegral.integral_same, sub_zero, ← div_neg, neg_sub]

/-- The limiting ratio in Corollary 1.1, for every fixed source and radial branch. -/
theorem integral_ratio :
    Tendsto (fun r => |deriv U r| ^ p / (∫ s in U r..U 0, f s)) (𝓝[>] 0)
      (𝓝 (p / (((m : ℝ) + 1) * (p - 1)))) := by
  have hf := h.fpos _ (h.pos 0 le_rfl)
  have hl := (pole_ratio h hk).div (potential_mean h hk) hf.ne'
  rw [mul_div_cancel_right₀ _ hf.ne'] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hdiff := sub_pos.mpr (decreasing h hk le_rfl hr'.le hr')
  rw [(h.du r hr').deriv, abs_neg, abs_of_pos (speed_pos h hk hr'),
    Pi.div_apply, div_div_div_cancel_right₀ hdiff.ne']

theorem smaller_coefficient_fails {a : ℝ}
    (ha : a < p / (((m : ℝ) + 1) * (p - 1))) :
    ∀ᶠ r in 𝓝[>] 0, a * (∫ s in U r..U 0, f s) < |deriv U r| ^ p := by
  filter_upwards [self_mem_nhdsWithin, (integral_ratio h hk).eventually
    (lt_mem_nhds ha)] with r hr hb
  have hr' : 0 < r := hr
  have hs := radial_integral_strict h hk hr'
  have hc : 0 < p / (((m : ℝ) + 1) * (p - 1)) :=
    div_pos (zero_lt_one.trans h.hp)
      (mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) (sub_pos.mpr h.hp))
  have hf := pos_of_mul_pos_right ((Real.rpow_nonneg (abs_nonneg _) _).trans_lt hs) hc.le
  exact (lt_div_iff₀ hf).mp hb

/-- The least admissible coefficient, including the global upper bound. -/
theorem optimal_integral_coefficient :
    IsLeast {a : ℝ | ∀ r > 0, |deriv U r| ^ p ≤ a * (∫ s in U r..U 0, f s)}
      (p / (((m : ℝ) + 1) * (p - 1))) := by
  refine ⟨fun _ hr => (radial_integral_strict h hk hr).le, ?_⟩
  intro a ha
  by_contra! hlt
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hb⟩ := (he.and
    (smaller_coefficient_fails h hk hlt)).exists
  exact (not_le_of_gt hb) (ha r hr)

/-- The same strict comparison in the height variable. -/
theorem phase_integral {s : ℝ} (hs : s ∈ Ioc 0 (U 0)) :
    P U Y p s ≤ p / (((m : ℝ) + 1) * (p - 1)) * (∫ x in s..U 0, f x) ∧
    (P U Y p s = p / (((m : ℝ) + 1) * (p - 1)) * (∫ x in s..U 0, f x) ↔
      s = U 0) := by
  obtain ⟨r, hr, hlr⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_zero h hk).eventually (gt_mem_nhds hs.1))).exists
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' hr (h.cu.mono Icc_subset_Ici_self)
    (show s ∈ Icc (U r) (U 0) from ⟨hlr.le, hs.2⟩)
  rw [phase_value h hk ht.1]
  exact radial_integral h hk ht.1

end
end PLaplace.Hyperbolic
