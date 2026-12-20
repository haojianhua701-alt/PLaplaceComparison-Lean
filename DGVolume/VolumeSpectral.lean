module

public import PLaplaceApplications

@[expose] public section

/-! # The Picone inequality and exponential test for a general volume measure

The weak formulation takes a measure as a parameter, so the same measure
occurs in the equation, the energy and the ball comparison. Absolute
continuity is used to transport almost-everywhere differentiability.
-/

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Set Filter MeasureTheory Topology TauCeti.Manifold PLaplace.Spectral PLaplace.Intrinsic
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {γ p D : ℝ} {u : M → ℝ} {f : ℝ → ℝ}
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {η : M → ℝ} {L : ℝ≥0} {Ω : Set M} {ν : Measure M}

variable (I) in
def WeakOn (ν : Measure M) (Ω : Set M) (p : ℝ) (u : M → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ φ : M → ℝ, Test I Ω φ →
    let μ := ν.restrict Ω
    let flux := fun x => ‖mgradient I u x‖ ^ (p-2) *
      ⟪mgradient I u x, mgradient I φ x⟫_ℝ
    Integrable flux μ ∧ Integrable (fun x => f (u x) * φ x) μ ∧
      (∫ x, flux x ∂μ) = ∫ x, f (u x) * φ x ∂μ

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem pairing (hac : ν ≪ TauCeti.riemannianVolume I M)
    (hp : 1 < p) (hΩ : IsOpen Ω) (hu : ∀ x ∈ Ω, 0 < u x)
    (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hw : WeakOn I ν Ω p u f)
    (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    let μ := ν.restrict Ω
    let H := fun x => f (u x) / u x ^ (p-1) * η x ^ p
    Integrable H μ ∧ ∃ F : M → ℝ, Integrable F μ ∧
      (∫ x, H x ∂μ) = (∫ x, F x ∂μ) ∧
      (∀ᵐ x ∂μ, F x ≤ ‖mgradient I η x‖ ^ p) := by
  let μ := ν.restrict Ω
  have he : (fun x => f (u x) / u x ^ (p-1) * η x ^ p) =ᵐ[μ]
      fun x => f (u x) * testFn p u η x := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [testFn, show 1-p = -(p-1) by ring, Real.rpow_neg (hu _ hx).le, div_eq_mul_inv]
    ring
  obtain ⟨hF,hG,hEq⟩ := hw _ (test_mem hp hΩ hu hd hη hc hs)
  refine ⟨hG.congr he.symm, _, hF, (integral_congr_ae he).trans hEq.symm, ?_⟩
  have hdiff : ∀ᵐ x ∂μ, MDifferentiableAt I 𝓘(ℝ) η x :=
    ae_restrict_of_ae (hac.ae_le (hη.ae_mdifferentiableAt (I := I)))
  filter_upwards [ae_restrict_mem hΩ.measurableSet, hdiff] with x hx hηx
  have dhu := (hd.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt (by norm_num)
  rw [grad_test hp (hu _ hx) dhu hηx]
  exact Picone.picone_bound p (u x) (η x) hp (hu x hx) (ht x)
    (mgradient I u x) (mgradient I η x)

variable [IsLocallyFiniteMeasure ν]

theorem energy_finite (hac : ν ≪ TauCeti.riemannianVolume I M)
    (hp : 1 < p) (hη : LipschitzWith L η) (hc : HasCompactSupport η) :
    Integrable (fun x => ‖mgradient I η x‖ ^ p) ν := by
  have hp₀ := zero_lt_one.trans hp
  have hm : Measurable (fun x => ‖mgradient I η x‖ ^ p) :=
    (measurable_norm_mgradient I η).pow_const p
  have hsub : Function.support (fun x => ‖mgradient I η x‖ ^ p) ⊆ tsupport η := by
    intro x hx
    by_contra hn
    have hz : mgradient I η x = 0 :=
      mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hn).mvfderiv_eq.trans
        mvfderiv_zero)
    apply hx
    simp [hz,Real.zero_rpow hp₀.ne']
  have hi : IntegrableOn (fun _ : M => (L : ℝ) ^ p) (tsupport η)
      ν :=
    continuousOn_const.integrableOn_compact hc
  apply (integrableOn_iff_integrable_of_support_subset hsub).mp
  apply Integrable.mono' hi hm.aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae (hac.ae_le (hη.ae_mdifferentiableAt (I := I)))] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _)
    (norm_mgradient_le_of_lipschitzOn univ_mem hη.lipschitzOnWith hx) hp₀.le

/-- The intrinsic real-integral inequality with the Lipschitz test
formulation of the weak equation. Both integrals are finite. -/
theorem picone_estimate (hac : ν ≪ TauCeti.riemannianVolume I M)
    (hp : 1 < p) (hΩ : IsOpen Ω) (hu : ∀ x ∈ Ω, 0 < u x)
    (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hw : WeakOn I ν Ω p u f)
    (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    (∫ x in Ω, f (u x) / u x ^ (p-1) * η x ^ p ∂ν) ≤
      ∫ x in Ω, ‖mgradient I η x‖ ^ p ∂ν := by
  obtain ⟨_,F,hF,hEq,hBound⟩ := pairing hac hp hΩ hu hd hw hη ht hc hs
  exact hEq.trans_le (integral_mono_ae hF (energy_finite hac hp hη hc).integrableOn hBound)

variable [CompleteSpace M]

/-- Picone's identity bounds the truncated mass by the full exponential
mass. The energy density is dominated pointwise almost everywhere. -/
theorem mass_bound (hac : ν ≪ TauCeti.riemannianVolume I M)
    (o : M) (hp : 1 < p) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : WeakOn I ν univ p u f)
    {Λ : ℝ} (hΛ : ∀ x, Λ ≤ f (u x) / u x ^ (p - 1))
    (hγ : 0 < γ) (n : ℕ)
    (hi : Integrable (fun x => Real.exp (-(γ * p) * dist x o))
      ν) :
    Λ * (∫ x, cutoff (dist · o) γ n x ^ p ∂ν) ≤
      γ ^ p * ∫ x, Real.exp (-(γ * p) * dist x o) ∂ν := by
  let : ProperSpace M := properSpace_of_completeSpace I
  have hp' := zero_lt_one.trans hp
  let η := cutoff (dist · o) γ n
  have hL := radial_cutoff_lipschitz o hγ n
  have hc : HasCompactSupport η :=
    cutoff_compact (r := (dist · o)) (fun R => isCompact_closedBall o R) hγ n
  have ht (x : M) : 0 ≤ η x := cutoff_nonneg _ _ _ _
  have hpair := pairing hac hp isOpen_univ (fun x _ => hu x) hd.contMDiffOn hw
    hL ht hc (subset_univ _)
  simp only [Measure.restrict_univ] at hpair
  obtain ⟨hH,F,hF,hEq,hBound⟩ := hpair
  have hmass : Integrable (fun x => η x ^ p) ν := by
    apply (hL.continuous.rpow_const (p := p) (fun _ => Or.inr hp'.le)).integrable_of_hasCompactSupport
    apply hc.mono
    intro x hx hz
    exact hx ((congrArg (fun t : ℝ => t ^ p) hz).trans (Real.zero_rpow hp'.ne'))
  rw [← integral_const_mul, ← integral_const_mul]
  refine le_trans (integral_mono (hmass.const_mul Λ) hH
    (fun x => mul_le_mul_of_nonneg_right (hΛ x) (Real.rpow_nonneg (ht x) p))) ?_
  rw [hEq]
  apply integral_mono_ae hF (hi.const_mul (γ ^ p))
  filter_upwards [hBound, hac.ae_le (hL.ae_mdifferentiableAt (I := I))] with x hx hdx
  refine hx.trans ?_
  calc
    _ ≤ (γ * Real.exp (-γ * dist x o)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (radial_cutoff_gradient o hγ n x hdx) hp'.le
    _ = _ := by
      rw [Real.mul_rpow hγ.le (Real.exp_pos _).le, ← Real.exp_mul,
        show -γ * dist x o * p = -(γ * p) * dist x o by ring]

/-- The p-spectral obstruction on a complete Riemannian manifold with
upper volume-growth exponent D. The proof uses the intrinsic distance. -/
theorem spectral_bound [NeZero ν] (hac : ν ≪ TauCeti.riemannianVolume I M)
    (o : M) (hp : 1 < p)
    (hf : ∀ s : ℝ, 0 < s → 0 < f s) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : WeakOn I ν univ p u f)
    (hD : 0 ≤ D) (hv : VolumeGrowth ν (dist · o) D) :
    sInf ((fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0) ≤ (D / p) ^ p := by
  let : ProperSpace M := properSpace_of_completeSpace I
  let S := (fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (div_pos (hf s hs) (Real.rpow_pos_of_pos hs _)).le
  have hΛ (x : M) : sInf S ≤ f (u x) / u x ^ (p - 1) := csInf_le hb ⟨_, hu x, rfl⟩
  have hp' := zero_lt_one.trans hp
  have hr : Continuous (dist · o) := (LipschitzWith.dist_left o).continuous
  have hcont : Continuous (fun γ : ℝ => γ ^ p) :=
    continuous_id.rpow_const (fun _ => Or.inr hp'.le)
  have hlim : Tendsto (fun γ : ℝ => γ ^ p) (𝓝[>] (D / p)) (𝓝 ((D / p) ^ p)) :=
    (hcont.tendsto _).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hγ' : 0 < γ := (div_nonneg hD hp'.le).trans_lt hγ
  have hi := integrable_exp hr (fun _ => dist_nonneg) (fun R => isCompact_closedBall o R)
    hv hD ((div_lt_iff₀ hp').mp hγ)
  have hpos : 0 < ∫ x, Real.exp (-(γ * p) * dist x o) ∂ν :=
    integral_exp_pos hi
  apply (mul_le_mul_iff_left₀ hpos).mp
  apply le_of_tendsto ((cutoff_mass_limit hr hp' hγ' hi).const_mul (sInf S))
  exact Eventually.of_forall fun n => mass_bound hac o hp hu hd hw hΛ hγ' n hi

end PLaplace.VolumeTransfer
end
