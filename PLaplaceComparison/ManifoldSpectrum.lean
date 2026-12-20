module

public import PLaplaceComparison.SpectralTest
public import PLaplaceComparison.GlobalWeak
public import PLaplaceComparison.GradientBound

@[expose] public section

/-! # The spectral test with the intrinsic distance

Use the Lipschitz constant of a truncated exponential in arbitrarily
small neighborhoods. This avoids differentiating the distance on the cut
locus or assigning any measure to the sphere at the cutoff radius.
-/

noncomputable section
namespace PLaplace.Intrinsic

open Bundle Set Filter MeasureTheory Topology TauCeti.Manifold PLaplace.Spectral
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace

section Metric
variable {X : Type*} [MetricSpace X] {γ : ℝ}

/-- On a set where γ exp(-γ r) is bounded by L, the positive-part
cutoff at any level is L-Lipschitz. -/
theorem radial_cutoff_lipschitzOn (o : X) (hγ : 0 < γ) (n : ℕ)
    {L : ℝ≥0} {s : Set X}
    (hs : ∀ x ∈ s, γ * Real.exp (-γ * dist x o) ≤ (L : ℝ)) :
    LipschitzOnWith L (cutoff (dist · o) γ n) s := by
  apply LipschitzOnWith.of_le_add_mul
  intro x hx y _
  have he := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-γ * dist y o - (-γ * dist x o)))
    (Real.exp_pos (-γ * dist x o)).le
  rw [← Real.exp_add,
    show -γ * dist x o + (-γ * dist y o - (-γ * dist x o)) = -γ * dist y o by ring] at he
  have hd : dist y o - dist x o ≤ dist x y := by
    rw [sub_le_iff_le_add, dist_comm x y]
    exact dist_triangle y x o
  have hb : Real.exp (-γ * dist x o) - Real.exp (-γ * dist y o) ≤ (L : ℝ) * dist x y := by
    calc
      _ ≤ γ * Real.exp (-γ * dist x o) * (dist y o - dist x o) := by
        linarith only [he]
      _ ≤ γ * Real.exp (-γ * dist x o) * dist x y :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg hγ.le (Real.exp_pos _).le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hs x hx) dist_nonneg
  apply max_le
  · have hy : Real.exp (-γ * dist y o) - Real.exp (-γ * n) ≤ cutoff (dist · o) γ n y :=
      le_max_left _ _
    linarith only [hb, hy]
  · exact add_nonneg (cutoff_nonneg _ _ _ _) (mul_nonneg L.2 dist_nonneg)

theorem radial_cutoff_lipschitz (o : X) (hγ : 0 < γ) (n : ℕ) :
    LipschitzWith ⟨γ, hγ.le⟩ (cutoff (dist · o) γ n) := by
  apply lipschitzOnWith_univ.mp
  apply radial_cutoff_lipschitzOn o hγ n
  intro x _
  exact mul_le_of_le_one_right hγ.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) dist_nonneg))

end Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {γ p D : ℝ} {u : M → ℝ} {f : ℝ → ℝ}

/-- Sharp pointwise estimate at each differentiability point. -/
theorem radial_cutoff_gradient (o : M) (hγ : 0 < γ) (n : ℕ) (x : M)
    (hd : MDifferentiableAt I 𝓘(ℝ) (cutoff (dist · o) γ n) x) :
    ‖mgradient I (cutoff (dist · o) γ n) x‖ ≤ γ * Real.exp (-γ * dist x o) := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  have hpos : 0 ≤ b := (mul_nonneg hγ.le (Real.exp_pos _).le).trans hb.le
  let s := {y | γ * Real.exp (-γ * dist y o) < b}
  have hcont : Continuous (fun y => γ * Real.exp (-γ * dist y o)) :=
    continuous_const.mul (continuous_const.mul (continuous_id.dist continuous_const)).rexp
  have hs : s ∈ 𝓝 x := (isOpen_lt hcont continuous_const).mem_nhds hb
  have hL : LipschitzOnWith ⟨b, hpos⟩ (cutoff (dist · o) γ n) s :=
    radial_cutoff_lipschitzOn o hγ n (fun _ hy => le_of_lt hy)
  exact hb'.not_ge (norm_mgradient_le_of_lipschitzOn hs hL hd)

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [CompleteSpace M]

/-- Picone's identity bounds the truncated mass by the full exponential
mass. The energy density is dominated pointwise almost everywhere. -/
theorem cutoff_inequality (o : M) (hp : 1 < p) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : Weak I univ p u f)
    {Λ : ℝ} (hΛ : ∀ x, Λ ≤ f (u x) / u x ^ (p - 1))
    (hγ : 0 < γ) (n : ℕ)
    (hi : Integrable (fun x => Real.exp (-(γ * p) * dist x o))
      (TauCeti.riemannianVolume I M)) :
    Λ * (∫ x, cutoff (dist · o) γ n x ^ p ∂TauCeti.riemannianVolume I M) ≤
      γ ^ p * ∫ x, Real.exp (-(γ * p) * dist x o) ∂TauCeti.riemannianVolume I M := by
  let : ProperSpace M := properSpace_of_completeSpace I
  have hp' := zero_lt_one.trans hp
  let η := cutoff (dist · o) γ n
  have hL := radial_cutoff_lipschitz o hγ n
  have hc : HasCompactSupport η :=
    cutoff_compact (r := (dist · o)) (fun R => isCompact_closedBall o R) hγ n
  have ht (x : M) : 0 ≤ η x := cutoff_nonneg _ _ _ _
  have hpair := picone_pairing hp isOpen_univ (fun x _ => hu x) hd.contMDiffOn hw
    hL ht hc (subset_univ _)
  simp only [Measure.restrict_univ] at hpair
  obtain ⟨hH,F,hF,hEq,hBound⟩ := hpair
  have hmass : Integrable (fun x => η x ^ p) (TauCeti.riemannianVolume I M) := by
    apply (hL.continuous.rpow_const (p := p) (fun _ => Or.inr hp'.le)).integrable_of_hasCompactSupport
    apply hc.mono
    intro x hx hz
    exact hx ((congrArg (fun t : ℝ => t ^ p) hz).trans (Real.zero_rpow hp'.ne'))
  rw [← integral_const_mul, ← integral_const_mul]
  refine le_trans (integral_mono (hmass.const_mul Λ) hH
    (fun x => mul_le_mul_of_nonneg_right (hΛ x) (Real.rpow_nonneg (ht x) p))) ?_
  rw [hEq]
  apply integral_mono_ae hF (hi.const_mul (γ ^ p))
  filter_upwards [hBound, hL.ae_mdifferentiableAt (I := I)] with x hx hdx
  refine hx.trans ?_
  calc
    _ ≤ (γ * Real.exp (-γ * dist x o)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (radial_cutoff_gradient o hγ n x hdx) hp'.le
    _ = _ := by
      rw [Real.mul_rpow hγ.le (Real.exp_pos _).le, ← Real.exp_mul,
        show -γ * dist x o * p = -(γ * p) * dist x o by ring]

/-- The p-spectral obstruction on a complete Riemannian manifold with
upper volume-growth exponent D. The proof uses the intrinsic distance. -/
theorem manifold_spectral_upper_bound (o : M) (hp : 1 < p)
    (hf : ∀ s : ℝ, 0 < s → 0 < f s) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : Weak I univ p u f)
    (hD : 0 ≤ D) (hv : VolumeGrowth (TauCeti.riemannianVolume I M) (dist · o) D) :
    sInf ((fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0) ≤ (D / p) ^ p := by
  let : ProperSpace M := properSpace_of_completeSpace I
  let : Nonempty M := ⟨o⟩
  let : NeZero (TauCeti.riemannianVolume I M) :=
    ⟨Measure.measure_univ_pos.mp volume_univ_pos⟩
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
  have hpos : 0 < ∫ x, Real.exp (-(γ * p) * dist x o) ∂TauCeti.riemannianVolume I M :=
    integral_exp_pos hi
  apply (mul_le_mul_iff_left₀ hpos).mp
  apply le_of_tendsto ((cutoff_mass_limit hr hp' hγ' hi).const_mul (sInf S))
  exact Eventually.of_forall fun n => cutoff_inequality o hp hu hd hw hΛ hγ' n hi

/-- Proposition 4.1 with Bishop's upper bound for metric balls as the
remaining geometric input. Here m denotes the dimension minus one. -/
theorem manifold_spectral_of_model (o : M) (hp : 1 < p)
    (hf : ∀ s : ℝ, 0 < s → 0 < f s) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : Weak I univ p u f)
    {K c : ℝ} {m : ℕ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hv : ∀ R : ℝ, 0 < R → (TauCeti.riemannianVolume I M).real (Metric.closedBall o R) ≤
      c * ∫ t in (0 : ℝ)..R, Existence.weight K t ^ m) :
    sInf ((fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0) ≤ ((m : ℝ) * K / p) ^ p :=
  manifold_spectral_upper_bound o hp hf hu hd hw (mul_nonneg (Nat.cast_nonneg _) hK)
    (volumeGrowth_of_model (m := m) hK hc hv)

end PLaplace.Intrinsic
end
