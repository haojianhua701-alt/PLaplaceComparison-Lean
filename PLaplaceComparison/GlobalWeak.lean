module

public import PLaplaceComparison.Intrinsic

@[expose] public section

/-!
# Entire weak solutions and normalization of the critical power

For Theorem 1.5 we first test the equation by one if the manifold is
compact. Once the source agrees with a power on the range of the solution,
constant rescaling gives the precise equation needed for classification.
The scaling argument uses the original weak identity for each test,
including its two integrability assertions.
-/

noncomputable section
namespace PLaplace.Intrinsic

open Bundle Set Filter MeasureTheory Topology TauCeti.Manifold
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {u : M → ℝ} {p q c t : ℝ} {f g : ℝ → ℝ}

/-- The volume of the whole manifold is positive, already on one chart. -/
theorem volume_univ_pos [Nonempty M] :
    0 < TauCeti.riemannianVolume I M univ := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have h : 0 < TauCeti.riemannianVolume I M (chartAt H x).source := by
    rw [TauCeti.riemannianVolume_apply_of_subset (α := x) (Subset.refl _)]
    exact TauCeti.chartRiemannianVolume_pos_of_isOpen_subset_source x
      (chartAt H x).open_source (Subset.refl _) ⟨x, mem_chart_source H x⟩
  exact h.trans_le (measure_mono (subset_univ _))

variable (I) in
omit [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- Constant functions are smooth and are admissible global tests on a
compact manifold. Their compositions with every chart have Lipschitz constant zero. -/
theorem constant_test (hc : IsCompact (univ : Set M)) (a : ℝ) :
    ContMDiff I 𝓘(ℝ) 1 (fun _ : M => a) ∧ Test I univ (fun _ : M => a) := by
  refine ⟨contMDiff_const, HasCompactSupport.of_support_subset_isCompact hc (subset_univ _),
    subset_univ _, ?_⟩
  intro h z _ _
  exact ⟨0, univ, univ_mem, (LipschitzWith.const a).lipschitzOnWith⟩

/-- Testing by the constant one on a compact manifold. This argument
also applies to a signed source with nonzero total integral. -/
theorem Weak.integral_eq_zero_of_compact (hw : Weak I univ p u f)
    (hc : IsCompact (univ : Set M)) :
    Integrable (fun x => f (u x)) (TauCeti.riemannianVolume I M) ∧
    (∫ x, f (u x) ∂TauCeti.riemannianVolume I M) = 0 := by
  obtain ⟨_, hi, he⟩ := hw _ (constant_test I hc 1).2
  simp only [Measure.restrict_univ, mul_one] at hi
  simp only [Measure.restrict_univ, mgradient_const, Pi.zero_apply, inner_zero_right,
    mul_zero, integral_zero, mul_one] at he
  exact ⟨hi, he.symm⟩

/-- A positive right hand side rules out closed manifolds. -/
theorem Weak.noncompact_of_positive [Nonempty M] (hw : Weak I univ p u f)
    (hf : ∀ x, 0 < f (u x)) : NoncompactSpace M := by
  constructor
  intro hc
  obtain ⟨hi, he⟩ := hw.integral_eq_zero_of_compact hc
  have hpos : 0 < ∫ x, f (u x) ∂TauCeti.riemannianVolume I M := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hf x).le) hi]
    have hs : Function.support (fun x => f (u x)) = univ :=
      eq_univ_of_forall fun x => (hf x).ne'
    rw [hs]
    exact volume_univ_pos
  exact hpos.ne' he

variable (I) in
omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- Pointwise homogeneity of the weak p-Laplacian flux, valid also where
the gradient vanishes and p is less than two. -/
theorem flux_smul (p : ℝ) (ht : 0 < t) (u φ : M → ℝ) (x : M) :
    ‖mgradient I (t • u) x‖ ^ (p - 2) * ⟪mgradient I (t • u) x, mgradient I φ x⟫_ℝ =
      t ^ (p - 1) *
        (‖mgradient I u x‖ ^ (p - 2) * ⟪mgradient I u x, mgradient I φ x⟫_ℝ) := by
  rw [mgradient_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.le,
    Real.mul_rpow ht.le (norm_nonneg _), real_inner_smul_left,
    show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one ht.ne']
  ring

/-- Only the values of the rescaled source on the actual range matter. -/
theorem Weak.rescale (hw : Weak I univ p u f) (ht : 0 < t)
    (hg : ∀ x : M, g (t * u x) = t ^ (p - 1) * f (u x)) :
    Weak I univ p (t • u) g := by
  intro φ hφ
  obtain ⟨hF, hG, he⟩ := hw φ hφ
  dsimp only
  simp only [flux_smul I p ht, Pi.smul_apply, smul_eq_mul, hg, mul_assoc]
  refine ⟨hF.const_mul _, hG.const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul, he]

/-- If t = c^(1/(q-p)), the new source has coefficient one. -/
theorem Weak.normalize_power (hw : Weak I univ p u f)
    (hu : ∀ x, 0 < u x) (hc : 0 < c) (hpq : p < q)
    (hf : ∀ x, f (u x) = c * u x ^ (q - 1)) :
    Weak I univ p ((c ^ (1 / (q - p))) • u) (fun s => s ^ (q - 1)) := by
  let t := c ^ (1 / (q - p))
  have ht : 0 < t := Real.rpow_pos_of_pos hc _
  have htc : t ^ (q - p) = c := by
    unfold t
    rw [one_div, Real.rpow_inv_rpow hc.le (sub_pos.mpr hpq).ne']
  have hpow : t ^ (q - 1) = t ^ (p - 1) * c := by
    rw [show q - 1 = p - 1 + (q - p) by ring, Real.rpow_add ht, htc]
  refine hw.rescale ht ?_
  intro x
  change (t * u x) ^ (q - 1) = _
  rw [Real.mul_rpow ht.le (hu x).le, hpow, hf, mul_assoc]

/-- The reduction preceding the critical classification in Theorem 1.5.
The power law is only needed up to the supremum, even if unattained. -/
theorem critical_normalization [Nonempty M] (hw : Weak I univ p u f)
    (hu : ∀ x, 0 < u x) (hd : ContMDiff I 𝓘(ℝ) 1 u)
    (hb : BddAbove (range u)) (hc : 0 < c) (hpq : p < q)
    (hf : ∀ s ∈ Ioc 0 (sSup (range u)), f s = c * s ^ (q - 1)) :
    let t := c ^ (1 / (q - p))
    NoncompactSpace M ∧ 0 < t ∧ (∀ x, 0 < (t • u) x) ∧
      ContMDiff I 𝓘(ℝ) 1 (t • u) ∧ BddAbove (range (t • u)) ∧
      sSup (range (t • u)) = t * sSup (range u) ∧
      Weak I univ p (t • u) (fun s => s ^ (q - 1)) := by
  let t := c ^ (1 / (q - p))
  have ht : 0 < t := Real.rpow_pos_of_pos hc _
  have hs (x : M) : u x ≤ sSup (range u) := le_csSup hb (mem_range_self x)
  have hfu (x : M) : f (u x) = c * u x ^ (q - 1) := hf _ ⟨hu x, hs x⟩
  have hn : NoncompactSpace M := hw.noncompact_of_positive fun x => by
    rw [hfu]
    exact mul_pos hc (Real.rpow_pos_of_pos (hu x) _)
  have hdt : ContDiff ℝ 1 (fun s : ℝ => t * s) := contDiff_const.mul contDiff_id
  have hbound : t * sSup (range u) ∈ upperBounds (range (t • u)) := by
    rintro _ ⟨x, rfl⟩
    exact mul_le_mul_of_nonneg_left (hs x) ht.le
  have hb' : BddAbove (range (t • u)) := ⟨_, hbound⟩
  refine ⟨hn, ht, (fun x => mul_pos ht (hu x)), hdt.contMDiff.comp hd, hb', ?_,
    hw.normalize_power hu hc hpq hfu⟩
  refine le_antisymm (csSup_le (range_nonempty _) (fun _ hx => hbound hx)) ?_
  rw [← le_div_iff₀' ht]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x, rfl⟩
  rw [le_div_iff₀' ht]
  exact le_csSup hb' (mem_range_self x)

end PLaplace.Intrinsic
end
