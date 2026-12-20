module

public import MetricVolume
public import VolumeAbsolute
public import VolumeSpectral
public import ModelTransfer
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

@[expose] public section

/-! # Picone's inequality and the spectral obstruction under a Ricci bound

The volume in the weak formulation is the Riemannian volume of the metric
appearing in the Ricci bound. All estimates for the volume of balls are
proved inside the argument. The equation uses the locally Lipschitz test
formulation. -/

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

local instance manifoldBorel : MeasurableSpace M := borel M
local instance manifoldIsBorel : BorelSpace M := ⟨rfl⟩

variable (I M) in
def dV : Measure M := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  exact riemannianVolumeMeasure I M (bundleMetric I M)

theorem lemma_2_5 (hp : 1 < p) (hΩ : IsOpen Ω) (hu : ∀ x ∈ Ω, 0 < u x)
    (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hw : WeakOn I (dV I M) Ω p u f)
    (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    (∫ x in Ω, f (u x) / u x ^ (p-1) * η x ^ p ∂dV I M) ≤
      ∫ x in Ω, ‖TauCeti.Manifold.mgradient I η x‖ ^ p ∂dV I M := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsLocallyFiniteMeasure (dV I M) := volume_locallyFinite (bundleMetric I M)
  exact picone_estimate (volume_absolutelyContinuous (bundleMetric I M)) hp hΩ hu hd hw hη ht hc hs

variable [ConnectedSpace M]

theorem growth_of_ricci (o : M) (hn : 2 ≤ Module.finrank ℝ E) (hk : 0 ≤ K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2)))) :
    Spectral.VolumeGrowth (dV I M) (dist · o) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  let m := Module.finrank ℝ E - 1
  have hvol := dg_open_model (I := I) (K := K) o hRic
  apply Spectral.volumeGrowth_of_model (m := m) hk (model_coefficient m)
  apply closed_volume o (dV I M) hk
  intro r hr
  rw [← riemannian_ball_eq (I := I) o hr]
  exact hvol r hr

/-- The source need only be positive. Its C² regularity is not used. -/
theorem proposition_4_1 (hn : 2 ≤ Module.finrank ℝ E) (hk : 0 ≤ K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hp : 1 < p) (hf : ∀ s : ℝ, 0 < s → 0 < f s) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : WeakOn I (dV I M) univ p u f) :
    sInf ((fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0) ≤
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K / p) ^ p := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : NeZero (dV I M) := volume_neZero (bundleMetric I M)
  have : IsLocallyFiniteMeasure (dV I M) := volume_locallyFinite (bundleMetric I M)
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  let m := Module.finrank ℝ E - 1
  exact spectral_bound (ν := dV I M)
    (volume_absolutelyContinuous (bundleMetric I M)) o hp hf hu hd hw
    (mul_nonneg (Nat.cast_nonneg m) hk) (growth_of_ricci o hn hk hRic)

end PLaplace.VolumeTransfer
end
