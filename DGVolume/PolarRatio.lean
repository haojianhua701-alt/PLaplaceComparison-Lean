module

public import PolarIntegral
public import WeakRay
public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovNonpositiveLocal

@[expose] public section

/-!
# Comparison of the polar density along minimizing rays

The density used in the signed ball integral is defined with the full normal
frame. Scaling the Jacobi fields identifies its product with the Euclidean
polar power as the transverse density of the unit-speed geodesic. We use
this identity both in the comparison and in the evaluation of the pole limit.
-/

noncomputable section
namespace PLaplace.PolarIntegral

open Bundle Manifold Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open PLaplace.Existence
open scoped ContDiff Manifold ENNReal Topology

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

/-- The flat value of both model radii is the identity. -/
theorem model_density_eq (K : ℝ) (m : ℕ) (t : ℝ) :
    HyperbolicModel.hyperbolicDensity K m t = weight K t ^ m := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A direction in the normal frame has the same length in the tangent metric. -/
theorem normalFrame_unit (g : SmoothRiemannianMetric I M) (x : M) (u : E) (hu : ‖u‖ = 1) :
    g.inner x (normalFrame g x u) (normalFrame g x u) = 1 := by
  rw [normalFrame_normSq, hu, one_pow]

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (x : M) (u : E)
  {K R : ℝ}

/-- The open segment has no conjugate points up to some radius strictly
larger than any prescribed member of it. -/
private theorem no_conjugate_extension (hu : ‖u‖ = 1) {b : ℝ}
    (hb : b ∈ radii g hg x u) (hbR : b < R) :
    ∃ L : ℝ, b < L ∧ L ≤ R ∧ ∀ t ∈ Ioo 0 L,
      ¬ ConjugatePoint.IsConjVec g hg x ((t • normalFrame g x u : TangentSpace I x) : E) := by
  obtain ⟨hb0,c,hc,hcb⟩ := hb
  have hcb0 : 0 < c*b := mul_pos (one_pos.trans hc) hb0
  have hv : normalFrame g x u ≠ 0 := by
    intro h
    have hunit := normalFrame_unit g x u hu
    simp [h] at hunit
  have hseg : (c*b) • normalFrame g x u ∈ Segment.Domain.SegmentDom g hg x := by
    simpa only [map_smul, smul_smul] using hcb
  refine ⟨min (c*b) R, lt_min (lt_mul_of_one_lt_left hb0 hc) hbR, min_le_right _ _, ?_⟩
  intro t ht
  have ht' : t / (c*b) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht.1 hcb0, (div_lt_one hcb0).mpr (ht.2.trans_le (min_le_left _ _))⟩
  have hno := Segment.Domain.segmentDom_no_conj g hg hseg (smul_ne_zero hcb0.ne' hv) _ ht'
  simpa only [smul_smul, div_mul_cancel₀ t hcb0.ne'] using hno

variable [T2Space (TangentBundle I M)]

private theorem polar_ratio_aux (hu : ‖u‖ = 1) (hd : 0 < Module.finrank ℝ E - 1)
    (hk : 0 ≤ K) {s : Set ℝ} (hs : s ⊆ radii g hg x u) (hi : WeakRay.Initial s)
    (hRic : ∀ b ∈ s, ∃ R > b,
      BonnetMyers.ricciBoundedBelowOn g {y : M | riemannianEDist I x y < ENNReal.ofReal R}
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2)))) :
    let m := Module.finrank ℝ E - 1
    let D := fun t : ℝ => t ^ m * normalDensity g hg x (t • u)
    WeakRay.Initial s ∧ (∀ t ∈ s, 0 ≤ D t) ∧
      AntitoneOn (fun t => D t / weight K t ^ m) s ∧
      Tendsto (fun t => D t / weight K t ^ m) (𝓝[>] 0) (𝓝 1) := by
  let m := Module.finrank ℝ E - 1
  let v := normalFrame g x u
  have hv : g.inner x v v = 1 := normalFrame_unit g x u hu
  have hvp : 0 < g.inner x v v := by rw [hv]; exact one_pos
  obtain ⟨w,hON,hw⟩ := Variation.PerpendicularFrame.exists_perp_pos g x v hvp
  have hperp (i : Fin m) : g.inner x v (w i) = 0 := (g.symm x v (w i)).trans (hw i)
  let J := fun t : ℝ => curveDensity g (intrinsicGeodesic g hg x v)
    (fun i => Exponential.Variation.intrinsicJacobi g hg x v (w i)) t
  have hJ (t : ℝ) (ht : 0 < t) :
      t ^ m * normalDensity g hg x (t • u) = J t := by
    rw [normalDensity, map_smul]
    exact Segment.Polar.expDens_scale g hg x v hvp (normalBasis g x)
      (normalBasis_inner g x) w hON hperp ht
  refine ⟨hi, fun t ht => mul_nonneg (pow_nonneg (hs ht).1.le _)
    (normalDensity_nonneg g hg x _), ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨R,hbR,hR⟩ := hRic b hb
    obtain ⟨L,hbL,hLR,hno⟩ := no_conjugate_extension g hg x u hu (hs hb) hbR
    have hRicL := ricciLowerAlong_intrinsicGeodesic_of_ball g hg x v hv (-(K^2)) L R hLR hR
    simp only [mul_neg] at hRicL
    have hanti : AntitoneOn (fun t => J t / weight K t ^ m) (Ioo 0 L) := by
      simpa only [J, m, hv, Real.sqrt_one, mul_one, model_density_eq] using
        intrHypRatioOfFrame_on g hg x v K L hk hd hvp w hON hperp hno hRicL
    have ha0 := (hs ha).1
    have hb0 := (hs hb).1
    change b ^ m * normalDensity g hg x (b • u) / weight K b ^ m ≤
      a ^ m * normalDensity g hg x (a • u) / weight K a ^ m
    rw [hJ a ha0, hJ b hb0]
    exact hanti ⟨ha0, hab.trans_lt hbL⟩ ⟨hb0,hbL⟩ hab
  · have hlim : Tendsto (fun t => J t / weight K t ^ m) (𝓝[>] 0) (𝓝 1) := by
      simpa only [J, m, hv, Real.sqrt_one, mul_one, model_density_eq] using
        Segment.Polar.poleLimit g hg x v K hk w hON
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact congrArg (fun a => a / weight K t ^ m) (hJ t ht).symm

variable [ConnectedSpace M]

omit [T2Space (TangentBundle I M)] in
/-- Each ray in the integral is a smooth unit-speed curve. It realizes the
distance to the pole at every admissible radius. -/
theorem normalExp_ray (hu : ‖u‖ = 1) :
    let γ := fun t : ℝ => normalExp g hg x (t • u)
    ContMDiff 𝓘(ℝ) I ∞ γ ∧
      (∀ t, ‖mfderiv 𝓘(ℝ) I γ t (1 : ℝ)‖ = 1) ∧
      (∀ t, 0 ≤ t → dist (γ t) x ≤ t) ∧
      ∀ t ∈ radii g hg x u, dist (γ t) x = t := by
  have hv := normalFrame_unit g x u hu
  simp only [normalExp_smul]
  refine ⟨intrinsicGeodesic_contMDiff g hg x _, ?_, ?_, ?_⟩
  · have speed (γ : ℝ → M) (he : γ = intrinsicGeodesic g hg x (normalFrame g x u))
        (t : ℝ) : ‖mfderiv 𝓘(ℝ) I γ t (1 : ℝ)‖ = 1 := by
      subst γ
      rw [norm_eq_sqrt_real_inner, hg.inner_eq]
      exact (congrArg Real.sqrt
        ((Exponential.intrinsicGeodesic_speedSq_eq g hg x (normalFrame g x u) t).trans hv)).trans
        Real.sqrt_one
    exact speed _ (funext (normalExp_smul g hg x u))
  · intro t ht
    have h := Exponential.intrinsicGeodesic_riemannianEDist_le g hg x (normalFrame g x u) ht
    rw [intrinsicGeodesic_zero, hv, Real.sqrt_one, one_mul, sub_zero, ← IsRiemannianManifold.out,
      edist_dist, dist_comm] at h
    exact (ENNReal.ofReal_le_ofReal_iff ht).mp h
  · intro t ht
    have h := Segment.Domain.mem_segmentDom.mp (Segment.Domain.segmentInt_subset g hg x ht.2)
    rw [normalFrame_sqrt, norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1.le,
      ← IsRiemannianManifold.out, edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_comm] at h
    rw [← normalExp_smul]
    exact h.symm

/-- The curvature bound is needed only on the open ball if the radii
are also restricted to that ball. -/
theorem polar_ratio_on (hu : ‖u‖ = 1) (hd : 0 < Module.finrank ℝ E - 1)
    (hk : 0 ≤ K)
    (hRic : BonnetMyers.ricciBoundedBelowOn g
      {y : M | riemannianEDist I x y < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2)))) :
    let m := Module.finrank ℝ E - 1
    let D := fun t : ℝ => t ^ m * normalDensity g hg x (t • u)
    let s := radii g hg x u ∩ Iio R
    WeakRay.Initial s ∧ (∀ t ∈ s, 0 ≤ D t) ∧
      AntitoneOn (fun t => D t / weight K t ^ m) s ∧
      Tendsto (fun t => D t / weight K t ^ m) (𝓝[>] 0) (𝓝 1) := by
  refine polar_ratio_aux g hg x u hu hd hk (s := radii g hg x u ∩ Iio R)
    inter_subset_left ?_ (fun _ hb => ⟨R,hb.2,hRic⟩)
  intro b hb a ha hab
  exact ⟨radii_initial g hg x u b hb.1 a ha hab, hab.trans_lt hb.2⟩

/-- For a global Ricci lower bound the ratio decreases on the entire
minimizing ray. The normalized density has right limit one at the pole. -/
theorem polar_ratio (hu : ‖u‖ = 1) (hd : 0 < Module.finrank ℝ E - 1)
    (hk : 0 ≤ K) (hRic : BonnetMyers.RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2)))) :
    let m := Module.finrank ℝ E - 1
    let D := fun t : ℝ => t ^ m * normalDensity g hg x (t • u)
    let s := radii g hg x u
    WeakRay.Initial s ∧ (∀ t ∈ s, 0 ≤ D t) ∧
      AntitoneOn (fun t => D t / weight K t ^ m) s ∧
      Tendsto (fun t => D t / weight K t ^ m) (𝓝[>] 0) (𝓝 1) :=
  polar_ratio_aux g hg x u hu hd hk (s := radii g hg x u) (Subset.rfl)
    (radii_initial g hg x u)
    (fun b _ => ⟨b+1, lt_add_one b, BonnetMyers.ricciBoundedBelowOn_of_global hRic⟩)

end PLaplace.PolarIntegral
end
