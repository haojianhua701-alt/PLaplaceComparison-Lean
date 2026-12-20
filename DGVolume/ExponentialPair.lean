module

public import VolumeSpectral

/-!
# Exponential test for a source bounded below

Test the weak equation by exp(-a u) η^p. The optimal pointwise factor is
obtained by evaluating the algebraic Picone inequality at (p - 1) / a.
The gradient of the solution can vanish, including when 1 < p < 2.
-/

@[expose] public section

noncomputable section
namespace PLaplace.VolumeTransfer

open Bundle Set Filter MeasureTheory Topology TauCeti.Manifold PLaplace.Intrinsic
open scoped Manifold ContDiff NNReal InnerProductSpace

private theorem exponential_picone {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p a t z : ℝ} (hp : 1 < p) (ha : 0 < a) (ht : 0 ≤ t) (hz : 0 ≤ z) (v w : F) :
    ‖v‖ ^ (p-2) * ⟪v, (t ^ p * (z * -a)) • v + (z * (p * t ^ (p-1))) • w⟫_ℝ ≤
      ((p-1)/a) ^ (p-1) * (z * ‖w‖ ^ p) := by
  let r := (p-1)/a
  have hr : 0 < r := div_pos (sub_pos.mpr hp) ha
  have h₁ : r ^ (p-1) * z * (p * t ^ (p-1) * r ^ (1-p)) = z * (p * t ^ (p-1)) := by
    calc
      _ = z * (p * t ^ (p-1)) * (r ^ (p-1) * r ^ (1-p)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hr, show p-1+(1-p) = 0 by ring, Real.rpow_zero, mul_one]
  have h₂ : r ^ (p-1) * z * (t ^ p * ((1-p) * r ^ (-p))) = t ^ p * (z * -a) := by
    have he : r ^ (p-1) * r ^ (-p) * (1-p) = -a := by
      rw [← Real.rpow_add hr, show p-1 + -p = -1 by ring, Real.rpow_neg_one,
        ← div_eq_inv_mul, div_eq_iff hr.ne']
      have he' : r * a = p-1 := div_mul_cancel₀ _ ha.ne'
      rw [show 1-p = -(p-1) by ring, ← he', neg_mul, mul_comm a r]
    calc
      _ = t ^ p * (z * (r ^ (p-1) * r ^ (-p) * (1-p))) := by ring
      _ = _ := by rw [he]
  have hid : (t ^ p * (z * -a)) • v + (z * (p * t ^ (p-1))) • w =
      (r ^ (p-1) * z) • ((p * t ^ (p-1) * r ^ (1-p)) • w +
        (t ^ p * ((1-p) * r ^ (-p))) • v) := by
    rw [smul_add, smul_smul, smul_smul, h₁, h₂, add_comm]
  rw [hid, real_inner_smul_right, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (Picone.picone_bound p r t hp hr ht v w)
    (mul_nonneg (Real.rpow_nonneg hr.le _) hz)).trans_eq (mul_assoc _ _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {p a c : ℝ} {u η : M → ℝ} {f : ℝ → ℝ} {L : ℝ≥0}

/-- Product and chain rules at every differentiability point of the cutoff. -/
theorem gradient_exponential_test {x : M} (hp : 1 < p)
    (du : MDifferentiableAt I 𝓘(ℝ) u x) (dη : MDifferentiableAt I 𝓘(ℝ) η x) :
    mgradient I (fun y => Real.exp (-a * u y) * η y ^ p) x =
      (η x ^ p * (Real.exp (-a * u x) * -a)) • mgradient I u x +
      (Real.exp (-a * u x) * (p * η x ^ (p-1))) • mgradient I η x := by
  let b := fun t : ℝ => Real.exp (-a * t)
  let d := fun t : ℝ => t ^ p
  have db : HasDerivAt b (Real.exp (-a * u x) * -a) (u x) :=
    (hasDerivAt_const_mul (x := u x) (-a)).exp
  have dd : HasDerivAt d (p * η x ^ (p-1)) (η x) :=
    Real.hasDerivAt_rpow_const (Or.inr hp.le)
  have hB := db.differentiableAt.comp_mdifferentiableAt du
  have hD := dd.differentiableAt.comp_mdifferentiableAt dη
  have hprod : mgradient I ((b ∘ u) * (d ∘ η)) x =
      b (u x) • mgradient I (d ∘ η) x + d (η x) • mgradient I (b ∘ u) x := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_mgradient, mvfderiv_mul hB hD]
    simp only [inner_add_left, real_inner_smul_left, inner_mgradient]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  change mgradient I ((b ∘ u) * (d ∘ η)) x = _
  rw [hprod, mgradient_comp_hasDerivAt db du, mgradient_comp_hasDerivAt dd dη,
    smul_smul, smul_smul, add_comm]

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [FiniteDimensional ℝ E] in
/-- Admissibility follows by writing the exponential as the negative power
of a strictly positive C¹ function. -/
theorem exponential_test_mem (a : ℝ) (hp : 1 < p) (hd : ContMDiff I 𝓘(ℝ) 1 u)
    (hη : LipschitzWith L η) (hc : HasCompactSupport η) :
    Test I univ (fun x => Real.exp (-a * u x) * η x ^ p) := by
  let v := fun x => Real.exp (a/(p-1) * u x)
  have hv : ContMDiff I 𝓘(ℝ) 1 v := by
    have h : ContDiff ℝ 1 (fun t : ℝ => Real.exp (a/(p-1) * t)) :=
      (contDiff_const.mul contDiff_id).exp
    exact h.contMDiff.comp hd
  have he : testFn p v η = (fun x => Real.exp (-a * u x) * η x ^ p) := by
    funext x
    have hpow : a/(p-1) * u x * (1-p) = -a * u x := by
      calc
        _ = -(a/(p-1) * (p-1)) * u x := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (sub_pos.mpr hp).ne']
    rw [testFn, show v x = Real.exp (a/(p-1) * u x) from rfl,
      ← Real.exp_mul, hpow, mul_comm]
  rw [← he]
  exact test_mem hp isOpen_univ (fun _ _ => Real.exp_pos _) hv.contMDiffOn hη hc (subset_univ _)

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {ν : Measure M}

/-- The weak equation supplies two finite integrals. Their common value has
an almost-everywhere upper bound on its flux integrand. -/
theorem exponential_pairing (hac : ν ≪ TauCeti.riemannianVolume I M)
    (hp : 1 < p) (ha : 0 < a) (hd : ContMDiff I 𝓘(ℝ) 1 u)
    (hw : WeakOn I ν univ p u f)
    (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x) (hc : HasCompactSupport η) :
    let H := fun x => f (u x) * (Real.exp (-a * u x) * η x ^ p)
    Integrable H ν ∧ ∃ F : M → ℝ, Integrable F ν ∧
      (∫ x, H x ∂ν) = (∫ x, F x ∂ν) ∧
      (∀ᵐ x ∂ν, F x ≤ ((p-1)/a) ^ (p-1) *
        (Real.exp (-a * u x) * ‖mgradient I η x‖ ^ p)) := by
  have h := hw _ (exponential_test_mem a hp hd hη hc)
  simp only [Measure.restrict_univ] at h
  obtain ⟨hF,hG,he⟩ := h
  refine ⟨hG, _, hF, he.symm, ?_⟩
  filter_upwards [hac.ae_le (hη.ae_mdifferentiableAt (I := I))] with x hx
  rw [gradient_exponential_test hp (hd.mdifferentiableAt (by norm_num)) hx]
  exact exponential_picone hp ha (ht x) (Real.exp_pos _).le _ _

variable [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsLocallyFiniteMeasure ν]

/-- The weighted p-energy of the cutoff is finite. -/
theorem weighted_energy_finite (hac : ν ≪ TauCeti.riemannianVolume I M)
    (hp : 1 < p) (ha : 0 < a) (hu : ∀ x, 0 < u x) (hd : ContMDiff I 𝓘(ℝ) 1 u)
    (hη : LipschitzWith L η) (hc : HasCompactSupport η) :
    Integrable (fun x => Real.exp (-a * u x) * ‖mgradient I η x‖ ^ p) ν := by
  have he : Continuous (fun x => Real.exp (-a * u x)) :=
    (continuous_const.mul hd.continuous).rexp
  refine (energy_finite hac hp hη hc).bdd_mul (c := 1) he.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hu x).le)

/-- Exponential energy inequality for a source bounded below on the range
of the positive solution. -/
theorem exponential_estimate (hac : ν ≪ TauCeti.riemannianVolume I M)
    (hp : 1 < p) (ha : 0 < a) (hu : ∀ x, 0 < u x) (hd : ContMDiff I 𝓘(ℝ) 1 u)
    (hw : WeakOn I ν univ p u f) (hf : ∀ x, c ≤ f (u x))
    (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x) (hc : HasCompactSupport η) :
    c * (∫ x, Real.exp (-a * u x) * η x ^ p ∂ν) ≤
      ((p-1)/a) ^ (p-1) * ∫ x, Real.exp (-a * u x) * ‖mgradient I η x‖ ^ p ∂ν := by
  obtain ⟨hH, F, hF, he, hb⟩ := exponential_pairing hac hp ha hd hw hη ht hc
  have hwgt : Continuous (fun x => Real.exp (-a * u x)) :=
    (continuous_const.mul hd.continuous).rexp
  have hpow := hη.continuous.rpow_const (p := p) (fun _ => Or.inr (zero_lt_one.trans hp).le)
  have hi : Integrable (fun x => Real.exp (-a * u x) * η x ^ p) ν :=
    (hwgt.mul hpow).integrable_of_hasCompactSupport (exponential_test_mem a hp hd hη hc).1
  rw [← integral_const_mul, ← integral_const_mul]
  refine le_trans (integral_mono (hi.const_mul c) hH (fun x =>
    mul_le_mul_of_nonneg_right (hf x)
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (ht x) _)))) ?_
  rw [he]
  exact integral_mono_ae hF ((weighted_energy_finite hac hp ha hu hd hη hc).const_mul _) hb

end PLaplace.VolumeTransfer
