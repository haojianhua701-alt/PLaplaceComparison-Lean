module

public import SpectralRicci
public import WeightedObstruction

@[expose] public section

/-! # The nonexistence assertion in Proposition 3.6 -/

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff ENNReal NNReal

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {u η : M → ℝ} {Ω : Set M} {K p : ℝ} {f : ℝ → ℝ} {L : ℝ≥0}

local instance obstructionBorel : MeasurableSpace M := borel M
local instance obstructionIsBorel : BorelSpace M := ⟨rfl⟩


variable [ConnectedSpace M]

theorem no_positive_minimum (hn : 2 ≤ Module.finrank ℝ E) (hk : 0 ≤ K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hp : 1 < p) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : WeakOn I (dV I M) univ p u f)
    {c : ℝ} (hf : ∀ x, c ≤ f (u x)) : c ≤ 0 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : NeZero (dV I M) := volume_neZero (bundleMetric I M)
  have : IsLocallyFiniteMeasure (dV I M) := volume_locallyFinite (bundleMetric I M)
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  exact no_positive_lower_bound (ν := dV I M) o
    (volume_absolutelyContinuous (bundleMetric I M)) hp hu hd hw
    (mul_nonneg (Nat.cast_nonneg _) hk) (growth_of_ricci o hn hk hRic) hf

/-- The last assertion of Proposition 3.6. The calculation uses
exponential tests and volume growth, without any comparison barrier. -/
theorem proposition_3_6_entire (hn : 2 ≤ Module.finrank ℝ E) (hk : 0 ≤ K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hp : 1 < p) :
    ¬ ∃ u : M → ℝ, (∀ x, 0 < u x) ∧ ContMDiff I 𝓘(ℝ) 1 u ∧
      WeakOn I (dV I M) univ p u Real.exp := by
  rintro ⟨u,hu,hd,hw⟩
  exact zero_lt_one.not_ge (no_positive_minimum hn hk hRic hp hu hd hw
    (fun x => Real.one_le_exp (hu x).le))

end PLaplace.VolumeTransfer
end
