module

public import AnnulusComparison
public import ContactBall
public import ExtendTests

/-! # Consequences of the weak equation tested on smooth functions -/

@[expose] public section

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.Existence PLaplace.WeakRay PLaplace.PolarIntegral
open scoped Manifold ContDiff ENNReal NNReal Interval

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {u G : M → ℝ} {Ω : Set M} {K p R : ℝ} {f h : ℝ → ℝ}

local instance smoothSolnBorel : MeasurableSpace M := borel M
local instance smoothSolnIsBorel : BorelSpace M := ⟨rfl⟩


variable {η : M → ℝ} {L : ℝ≥0} {a : ℝ}

theorem extend_dV (hw : SmoothWeakOn I (dV I M) Ω p u f) (hΩ : IsOpen Ω)
    (hp : 1 < p) (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω) : WeakOn I (dV I M) Ω p u f := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsLocallyFiniteMeasure (dV I M) := volume_locallyFinite (bundleMetric I M)
  exact hw.extend (volume_absolutelyContinuous (bundleMetric I M)) hΩ hp hd

theorem lemma_2_5_smooth (hp : 1 < p) (hΩ : IsOpen Ω) (hu : ∀ x ∈ Ω, 0 < u x)
    (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hw : SmoothWeakOn I (dV I M) Ω p u f)
    (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x)
    (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    (∫ x in Ω, f (u x) / u x ^ (p-1) * η x ^ p ∂dV I M) ≤
      ∫ x in Ω, ‖TauCeti.Manifold.mgradient I η x‖ ^ p ∂dV I M := by
  exact lemma_2_5 hp hΩ hu hd (extend_dV hw hΩ hp hd) hη ht hc hs

variable [ConnectedSpace M]

theorem lemma_2_6_smooth (o : M) (hn : 2 ≤ Module.finrank ℝ E)
    (hp : 1 < p) (hk : 0 ≤ K) (hR : 0 < R)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hh : ContinuousOn h (Icc 0 R)) (hnn : ∀ t ∈ Icc 0 R, 0 ≤ h t)
    (hΩ : IsOpen Ω) (hsub : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : SmoothWeakOn I (dV I M) Ω p u f)
    (hf : ∀ x ∈ ball o R, 0 < f (u x))
    (hle : ∀ x ∈ ball o R, h (dist x o) ≤ f (u x))
    (hs : (sphere o R).Nonempty) :
    (∫ t in (0:ℝ)..R, (∫ s in (0:ℝ)..t,
        (weight K s / weight K t) ^ (Module.finrank ℝ E - 1) * h s) ^ (1 / (p - 1))) ≤
      u o - sInf (u '' sphere o R) := by
  exact lemma_2_6 o hn hp hk hR hRic hh hnn hΩ hsub hu
    (extend_dV hw hΩ hp hu) hf hle hs

theorem annulus_comparison_smooth (o : M) (hn : 2 ≤ Module.finrank ℝ E)
    (hp : 1 < p) (hk : 0 ≤ K) (ha : 0 < a) (haR : a < R)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hΩ : IsOpen Ω) (hsub : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : SmoothWeakOn I (dV I M) Ω p u f)
    (hpos : ∀ x ∈ closedBall o R, 0 < u x)
    (hf : ∀ x ∈ ball o R, 0 < f (u x))
    (hS : (sphere o a).Nonempty)
    {x : M} (ha' : a < dist x o) (hR' : dist x o < R) :
    sInf (u '' sphere o a) * (annulusProfile (Module.finrank ℝ E - 1) p K R (dist x o) /
      annulusProfile (Module.finrank ℝ E - 1) p K R a) ≤ u x := by
  exact annulus_comparison o hn hp hk ha haR hRic hΩ hsub hu
    (extend_dV hw hΩ hp hu) hpos hf hS ha' hR'

theorem proposition_3_6_entire_smooth (hn : 2 ≤ Module.finrank ℝ E) (hk : 0 ≤ K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hp : 1 < p) :
    ¬ ∃ u : M → ℝ, (∀ x, 0 < u x) ∧ ContMDiff I 𝓘(ℝ) 1 u ∧
      SmoothWeakOn I (dV I M) univ p u Real.exp := by
  rintro ⟨u,hu,hd,hw⟩
  exact proposition_3_6_entire hn hk hRic hp
    ⟨u,hu,hd,extend_dV hw isOpen_univ hp hd.contMDiffOn⟩

theorem proposition_4_1_smooth (hn : 2 ≤ Module.finrank ℝ E) (hk : 0 ≤ K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hp : 1 < p) (hf : ∀ s : ℝ, 0 < s → 0 < f s) (hu : ∀ x, 0 < u x)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : SmoothWeakOn I (dV I M) univ p u f) :
    sInf ((fun s : ℝ => f s / s ^ (p - 1)) '' Ioi 0) ≤
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K / p) ^ p := by
  exact proposition_4_1 hn hk hRic hp hf hu hd (extend_dV hw isOpen_univ hp hd.contMDiffOn)

end PLaplace.VolumeTransfer
end
