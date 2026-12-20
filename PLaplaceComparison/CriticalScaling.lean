module

public import PLaplaceComparison.WeakChart

@[expose] public section

/-! # Normalization of the critical weak equation

Once the source is a power on the range of the solution, scaling the
dependent variable removes its coefficient. The calculation acts on
the weak equation, including the points where the gradient vanishes.
-/

namespace PLaplace.Normal.LocalData

open Set MeasureTheory
open scoped Classical ContDiff

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)

private theorem part_scale (t : ℝ) (u : E → ℝ) (v x : E) :
    part v (fun y => t * u y) x = t * part v u x := by
  change fderiv ℝ (t • u) x v = t * fderiv ℝ u x v
  simp only [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]

-- The coordinate coefficients are extended beyond the chart. No sign
-- condition on the resulting quadratic form is needed there.
private theorem rpow_pos_factor {b : ℝ} (hb : 0 < b) (y z : ℝ) :
    (b * y) ^ z = b ^ z * y ^ z := by
  rcases le_or_gt 0 y with hy | hy
  · exact Real.mul_rpow hb.le hy
  rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg hb hy), Real.rpow_def_of_pos hb,
    Real.rpow_def_of_neg hy, Real.log_mul hb.ne' hy.ne, add_mul, Real.exp_add, mul_assoc]

theorem weightedFlux_scale {t : ℝ} (ht : 0 < t) (p : ℝ) (ρ u : E → ℝ)
    (i : Option ι) (x : E) :
    d.weightedFlux p ρ (fun y => t * u y) i x =
      t ^ (p-1) * d.weightedFlux p ρ u i x := by
  have hQ : d.Q (fun y => t * u y) x = t ^ 2 * d.Q u x := by
    unfold Q
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [part_scale, part_scale]
    ring
  have hF : d.raisedFlux ρ (fun y => t * u y) i x = t * d.raisedFlux ρ u i x := by
    unfold raisedFlux
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [part_scale]
    ring
  have hpow : (t ^ 2) ^ (p/2-1) * t = t ^ (p-1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht.le, ← Real.rpow_add_one ht.ne',
      show (2:ℝ) * (p/2-1) + 1 = p-1 by ring]
  unfold weightedFlux
  rw [hQ, hF, rpow_pos_factor (sq_pos_of_ne_zero ht.ne'), ← hpow]
  ring

/-- Scaling by a positive constant preserves the exact upper endpoint,
even when the solution does not attain it. -/
theorem scaled_supremum {α : Type*} {u : α → ℝ} {O : Set α} {a t : ℝ}
    (ht : 0 < t) (ha : IsLUB (u '' O) a) :
    IsLUB ((fun x => t * u x) '' O) (t * a) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact mul_le_mul_of_nonneg_left (ha.1 ⟨x,hx,rfl⟩) ht.le
  intro b hb
  apply (le_div_iff₀' ht).mp
  apply ha.2
  rintro _ ⟨x,hx,rfl⟩
  exact (le_div_iff₀' ht).mpr (hb ⟨x,hx,rfl⟩)

/-- The normalization in Theorem 1.5, with q equal to the critical
Sobolev exponent. Only the values of the source on (0,a] enter. -/
theorem weak_critical_scale [MeasurableSpace E] {μ : Measure E} {O : Set E}
    {u : E → ℝ} {f : ℝ → ℝ} {a c p q : ℝ}
    (hpq : p < q) (hc : 0 < c) (hu : ∀ x ∈ O, u x ∈ Ioc 0 a)
    (hf : ∀ s ∈ Ioc 0 a, f s = c * s ^ (q-1)) (he : d.WeakOn μ p u f O) :
    let t := c ^ (1 / (q-p))
    0 < t ∧ (∀ x ∈ O, t * u x ∈ Ioc 0 (t * a)) ∧
      d.WeakOn μ p (fun x => t * u x) (fun s => s ^ (q-1)) O := by
  let t := c ^ (1 / (q-p))
  have ht : 0 < t := Real.rpow_pos_of_pos hc _
  have htc : t ^ (q-p) = c := by
    unfold t
    rw [← Real.rpow_mul hc.le, div_mul_cancel₀ _ (sub_pos.mpr hpq).ne', Real.rpow_one]
  have htq : t ^ (q-1) = t ^ (p-1) * c := by
    rw [show q-1 = p-1 + (q-p) by ring, Real.rpow_add ht, htc]
  have hsource (x : E) (hx : x ∈ O) : (t * u x) ^ (q-1) = t ^ (p-1) * f (u x) := by
    rw [Real.mul_rpow ht.le (hu x hx).1.le, htq, hf _ (hu x hx), mul_assoc]
  refine ⟨ht,fun x hx => ⟨mul_pos ht (hu x hx).1,
    mul_le_mul_of_nonneg_left (hu x hx).2 ht.le⟩,?_⟩
  intro φ hφ hk hs
  calc
    (∫ x, (∑ i, d.weightedFlux p (density d.G) (fun y => t * u y) i x *
        part (d.e i) φ x) ∂μ) =
        ∫ x, t ^ (p-1) * (∑ i, d.weightedFlux p (density d.G) u i x *
          part (d.e i) φ x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [d.weightedFlux_scale ht, mul_assoc]
    _ = t ^ (p-1) * ∫ x, density d.G x * f (u x) * φ x ∂μ := by
      rw [integral_const_mul, he φ hφ hk hs]
    _ = ∫ x, density d.G x * (t * u x) ^ (q-1) * φ x ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ O
      · rw [hsource x hx]
        ring
      have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
      simp [hz]

end
end PLaplace.Normal.LocalData
