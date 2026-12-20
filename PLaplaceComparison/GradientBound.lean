module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

@[expose] public section

/-! # A local Lipschitz constant bounds the Riemannian gradient

Apply the function to a geodesic with arbitrary initial velocity. Only a
neighborhood of the initial time is used, so completeness is unnecessary.
-/

namespace PLaplace.Intrinsic
open Set Filter Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

theorem norm_mgradient_le_of_lipschitzOn {η : M → ℝ} {x : M}
    {s : Set M} {L : ℝ≥0} (hs : s ∈ 𝓝 x) (hl : LipschitzOnWith L η s)
    (hd : MDifferentiableAt I 𝓘(ℝ) η x) : ‖mgradient I η x‖ ≤ (L : ℝ) := by
  rw [norm_mgradient_eq_norm_mvfderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ L.2
  intro w
  let γ := maximalGeodesic I M x w
  let T := geodesicInterval I M x w
  have hT : T ∈ 𝓝 (0 : ℝ) := isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic (I := I) x w
  have hγ := hgeo.hasMFDerivAt_zero hT
  have h0 : γ 0 = x := hgeo.base_eq
  have hη : MDifferentiableAt I 𝓘(ℝ) η (γ 0) := by rwa [h0]
  have hder := hasDerivAt_comp_curve hη hγ
  have hγs : γ ⁻¹' s ∈ 𝓝 (0 : ℝ) := by
    apply hγ.continuousAt.preimage_mem_nhds
    change s ∈ 𝓝 (γ 0)
    rwa [h0]
  have hL : LipschitzOnWith ‖w‖₊ γ T := lipschitzOnWith_maximalGeodesic
  have hcomp : LipschitzOnWith (L * ‖w‖₊) (η ∘ γ) (T ∩ γ ⁻¹' s) :=
    hl.comp (hL.mono inter_subset_left) fun _ h => h.2
  have h := norm_deriv_le_of_lipschitzOn (inter_mem hT hγs) hcomp
  rw [hder.deriv, NNReal.coe_mul, coe_nnNorm] at h
  rw [h0] at h
  exact h

end PLaplace.Intrinsic
