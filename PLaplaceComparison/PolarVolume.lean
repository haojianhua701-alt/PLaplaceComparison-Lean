module

public import PLaplaceComparison.PolarComparison
public import PLaplaceComparison.ManifoldSpectrum

@[expose] public section

/-! # From a polar disintegration to the spectral obstruction

The data below describe a polar integration formula with a cut time.
The comparison with the model volume is a conclusion. The construction
of polar data from the exponential map is a separate geometric problem.
-/

namespace PLaplace.Polar
open Set MeasureTheory Filter Topology Existence
open scoped Manifold ContDiff

variable {Θ : Type*} [MeasurableSpace Θ] {m : ℕ} {K R : ℝ}

def RadialData (m : ℕ) (K : ℝ) (b : ℝ) (D : ℝ → ℝ)
    (A Q : ℝ → Fin m → Fin m → ℝ) : Prop :=
  D 0 = 0 ∧ Tendsto (fun t => D t / t ^ m) (𝓝[>] 0) (𝓝 1) ∧
  (∀ t ∈ Ioo 0 b, 0 < D t) ∧
  (∀ t ∈ Ioo 0 b, HasDerivAt D (Bochner.tr (A t) * D t) t) ∧
  (∀ t ∈ Ioo 0 b, ∀ i j, A t i j = A t j i) ∧
  (∀ t ∈ Ioo 0 b, ∀ i j, HasDerivAt (fun s => A s i j)
    (-(∑ l, A t i l * A t l j) - Q t i j) t) ∧
  (∀ t ∈ Ioo 0 b, -(m : ℝ) * K ^ 2 ≤ Bochner.tr (Q t))

/-- A ball disintegration up to the cut time, with the first variation
and the Riccati equation along its rays. No model bound occurs here. -/
def PolarFormula (σ : Measure Θ) (m : ℕ) (K R V : ℝ) : Prop :=
  ∃ (T : Θ → ℝ) (D : Θ → ℝ → ℝ) (A Q : Θ → ℝ → Fin m → Fin m → ℝ),
    (∀ θ, T θ ∈ Icc 0 R) ∧
    (∀ θ, RadialData m K (T θ) (D θ) (A θ) (Q θ)) ∧
    (∀ θ, IntervalIntegrable (D θ) volume 0 (T θ)) ∧
    Integrable (fun θ => ∫ t in (0:ℝ)..T θ, D θ t) σ ∧
    V = ∫ θ, (∫ t in (0:ℝ)..T θ, D θ t) ∂σ

theorem ball_volume {σ : Measure Θ} [IsFiniteMeasure σ] {V : ℝ}
    (hm : 0 < m) (hk : 0 ≤ K) (h : PolarFormula σ m K R V) :
    V ≤ σ.real univ * ∫ t in (0:ℝ)..R, weight K t ^ m := by
  obtain ⟨T,D,A,Q,hT,hD,hint,hi,rfl⟩ := h
  rw [← smul_eq_mul, ← integral_const]
  apply integral_mono hi (integrable_const _)
  intro θ
  obtain ⟨h₀,hlim,hpos,hd,hs,hA,hric⟩ := hD θ
  have bound := (density_comparison hm hk h₀ hlim hpos hd hs hA hric).2
  have hcont := (weight_cont K).pow m
  calc
    (∫ t in (0:ℝ)..T θ, D θ t) ≤ ∫ t in (0:ℝ)..T θ, weight K t ^ m := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo
        (hT θ).1 (hint θ) (hcont.intervalIntegrable _ _)
      intro t ht
      exact bound t ⟨ht.1.le, ht.2⟩
    _ ≤ ∫ t in (0:ℝ)..R, weight K t ^ m := by
      apply intervalIntegral.integral_mono_interval le_rfl (hT θ).1 (hT θ).2 _
        (hcont.intervalIntegrable _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact pow_nonneg (weight_pos K hk t ht.1).le _

open Bundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [CompleteSpace M] {u : M → ℝ} {p : ℝ} {f : ℝ → ℝ}

theorem spectrum_of_polar_formula (o : M) (hp : 1 < p)
    (hf : ∀ s : ℝ, 0 < s → 0 < f s) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : Intrinsic.Weak I univ p u f)
    (hm : 0 < m) (hK : 0 ≤ K) (σ : Measure Θ) [IsFiniteMeasure σ]
    (hσ : 0 ≤ σ.real univ)
    (hvol : ∀ R > 0, PolarFormula σ m K R
      ((TauCeti.riemannianVolume I M).real (Metric.closedBall o R))) :
    sInf ((fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0) ≤ ((m : ℝ) * K / p) ^ p :=
  Intrinsic.manifold_spectral_of_model o hp hf hu hd hw hK hσ
    (fun R hR => ball_volume hm hK (hvol R hR))

end PLaplace.Polar
