module

public import PLaplaceCombined
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-! # The strict test and the limits in the ball comparison -/

noncomputable section
namespace PLaplace.StrictBall
open Set Filter Metric MeasureTheory Topology
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {ν : Measure M} [ν.IsOpenPosMeasure] {o : M} {R p δ : ℝ} {F w H G : M → ℝ}

/-- A strict scaling of the comparison function allows a source which
vanishes on some radii. Only the actual source is strictly positive. -/
theorem vanish_at_center (hR : 0 < R) (hp : 1 < p) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hw : ContinuousAt w o) (hf : ∀ x ∈ ball o R, 0 < F x)
    (hle : ∀ x ∈ ball o R, H x ≤ F x)
    (hi : IntegrableOn (fun x => F x * w x ^ 2) (ball o R) ν)
    (hj : IntegrableOn (fun x => H x * w x ^ 2) (ball o R) ν)
    (ht : (∫ x in ball o R, F x * w x ^ 2 ∂ν) ≤ δ ^ (p-1) *
      ∫ x in ball o R, G x ∂ν)
    (hc : (∫ x in ball o R, G x ∂ν) ≤ ∫ x in ball o R, H x * w x ^ 2 ∂ν) :
    w o = 0 := by
  have h1 := setIntegral_mono_on hj hi measurableSet_ball
    (fun x hx => mul_le_mul_of_nonneg_right (hle x hx) (sq_nonneg (w x)))
  have h2 := ht.trans (mul_le_mul_of_nonneg_left (hc.trans h1) (Real.rpow_nonneg hδ.1.le _))
  by_contra hne
  have hpos : 0 < ∫ x in ball o R, F x * w x ^ 2 ∂ν := by
    have hn : 0 ≤ᵐ[ν.restrict (ball o R)] (fun x => F x * w x ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact mul_nonneg (hf x hx).le (sq_nonneg _)
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
    apply ν.measure_pos_of_mem_nhds (x := o)
    filter_upwards [hw.eventually_ne hne, ball_mem_nhds o hR] with x hx hx'
    exact ⟨mul_ne_zero (hf x hx').ne' (pow_ne_zero _ hx),hx'⟩
  exact (mul_lt_of_lt_one_left hpos (Real.rpow_lt_one hδ.1.le hδ.2 (sub_pos.mpr hp))).not_ge h2

omit [MeasurableSpace M] [BorelSpace M] in
/-- Pass from strict boundary data to the minimum, then let δ tend to one. -/
theorem drop [ProperSpace M] {u : M → ℝ} {J : ℝ → ℝ}
    (hs : (sphere o R).Nonempty) (hu : ContinuousOn u (sphere o R)) (h0 : J 0 = 0)
    (hw : ∀ δ ∈ Ioo (0:ℝ) 1, ∀ b : ℝ, (∀ x ∈ sphere o R, b < δ * J R + u x) →
      max (b - δ * J (dist o o) - u o) 0 = 0) :
    J R ≤ u o - sInf (u '' sphere o R) := by
  obtain ⟨q,hq,hmin⟩ := (isCompact_sphere o R).exists_isMinOn hs hu
  have he : IsLeast (u '' sphere o R) (u q) := by
    refine ⟨mem_image_of_mem u hq,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hmin hx
  rw [he.csInf_eq, le_sub_iff_add_le]
  have ht : Tendsto (fun δ : ℝ => δ * J R + u q) (𝓝[<] 1) (𝓝 (J R + u q)) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio (1:ℝ)) (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 1) (𝓝 1))).mul_const (J R)).add_const (u q)
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with δ hδ
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  have hh := hw δ hδ b (fun _ hx => hb.trans_le (add_le_add_right (hmin hx) _))
  rw [dist_self,h0,mul_zero,sub_zero] at hh
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hh)

end PLaplace.StrictBall
end
