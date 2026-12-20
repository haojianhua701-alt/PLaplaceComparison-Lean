module

public import PLaplaceComparison.GreenFlux
public import PLaplaceComparison.WeakTransform

@[expose] public section

/-!
# The Green potential on the open set of intermediate heights

The radial equation gives the derivative of the reciprocal flux.
The weak change of variable is carried out with the original volume
measure on M. The sign criterion also applies at critical points.
-/

noncomputable section
namespace PLaplace.Intrinsic

open Bundle Set Function Filter MeasureTheory Topology TauCeti.Manifold
open Green Flux Phase
open scoped Manifold ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {u : M → ℝ} {p K : ℝ} {m : ℕ} {f U Y : ℝ → ℝ}

section Pointwise
variable {x : M} (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (du : MDifferentiableAt I 𝓘(ℝ) u x) (hs : u x ∈ Ioo 0 (U 0))
include h hk du hs

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem green_radius_norm :
    ‖mgradient I (radius U ∘ u) x‖ = ‖mgradient I u x‖ / Y (radius U (u x)) := by
  have hy := Hyperbolic.speed_pos h hk (radius_spec h hk hs).1
  rw [mgradient_comp_hasDerivAt (radius_derivative h hk hs) du, norm_smul,
    norm_inv, norm_neg, Real.norm_of_nonneg hy.le, inv_mul_eq_div]

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem green_density :
    Green.source m p K U Y f (u x) (‖mgradient I (radius U ∘ u) x‖ ^ 2) =
      multiplier m p K U Y (u x) * f (u x) -
        deriv (multiplier m p K U Y) (u x) * ‖mgradient I u x‖ ^ p := by
  have hy := Hyperbolic.speed_pos h hk (radius_spec h hk hs).1
  unfold Green.source
  rw [(multiplier_derivative h hk hs).deriv, ← Real.rpow_two,
    ← Real.rpow_mul (norm_nonneg _), show (2:ℝ) * (p/2) = p by ring,
    green_radius_norm h hk du hs, Real.div_rpow (norm_nonneg _) hy.le]
  unfold multiplier
  ring

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem green_nonneg_iff :
    0 ≤ Green.source m p K U Y f (u x) (‖mgradient I (radius U ∘ u) x‖ ^ 2) ↔
      ‖mgradient I u x‖ ≤ Y (radius U (u x)) := by
  have hr := (radius_spec h hk hs).1
  have hy := Hyperbolic.speed_pos h hk hr
  have hp := zero_lt_one.trans h.hp
  have hc := div_pos (h.fpos _ hs.1) (mul_pos (pow_pos (s_pos hk hr) m)
    (Real.rpow_pos_of_pos hy (p-1)))
  unfold Green.source
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
    show (2:ℝ) * (p/2) = p by ring, green_radius_norm h hk du hs,
    mul_nonneg_iff_of_pos_left hc, sub_nonneg]
  have H := Real.rpow_le_rpow_iff (div_nonneg (norm_nonneg (mgradient I u x)) hy.le)
    zero_le_one hp
  rw [Real.one_rpow] at H
  exact H.trans (div_le_one hy)

end Pointwise

/-- The distributional identity of Proposition 5.1 on the open set
where the solution takes values strictly between zero and U(0).
The equality is proved without a prior gradient comparison. -/
theorem green_identity (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : Weak I univ p u f) :
    ∃ A : ℝ, (∀ r > 0, Tendsto
      (fun R => ∫ t in r..R, (S K t) ^ (-(m:ℝ) / (p-1))) atTop
      (𝓝 (primitive m p K A r))) ∧
    (∀ x, u x ∈ Ioo 0 (U 0) →
      (0 ≤ Green.source m p K U Y f (u x) (‖mgradient I (radius U ∘ u) x‖ ^ 2) ↔
        ‖mgradient I u x‖ ≤ Y (radius U (u x)))) ∧
    ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ → HasCompactSupport φ →
      (∀ x ∈ tsupport φ, u x ∈ Ioo 0 (U 0)) →
      let μ := TauCeti.riemannianVolume I M
      let g := primitive m p K A ∘ radius U ∘ u
      let L := fun x => ‖mgradient I g x‖ ^ (p-2) * ⟪mgradient I g x, mgradient I φ x⟫_ℝ
      let R := fun x => Green.source m p K U Y f (u x)
        (‖mgradient I (radius U ∘ u) x‖ ^ 2) * φ x
      Integrable L μ ∧ Integrable R μ ∧ (∫ x, L x ∂μ) = ∫ x, R x ∂μ := by
  obtain ⟨A,hA⟩ := primitive_normalization h.hm h.hp hk
  have du := hd.mdifferentiable (by norm_num)
  refine ⟨A,hA,fun x hx => green_nonneg_iff h hk (du x) hx,?_⟩
  intro φ hφ hc hs
  have he : (fun x => Green.source m p K U Y f (u x)
      (‖mgradient I (radius U ∘ u) x‖ ^ 2) * φ x) =
      fun x => (multiplier m p K U Y (u x) * f (u x) -
        deriv (multiplier m p K U Y) (u x) * ‖mgradient I u x‖ ^ p) * φ x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · exact congrArg (· * φ x) (green_density h hk (du x) (hs x hx))
    · simp only [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  dsimp only
  rw [he]
  exact weak_transform (T := primitive m p K A ∘ radius U) hd hw h.hp hφ hc hs isOpen_Ioo
    (multiplier_smooth h hk) (fun _ ht => transform_derivative h hk A ht)

end PLaplace.Intrinsic
end
