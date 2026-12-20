module

public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.Polar.Evaluation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integration of signed functions on a Riemannian ball

Apply the area identity to the inverse image of each measurable subset of
the ball. This identifies the restricted volume as a pushforward measure.
The formula for integrable real functions then follows by changing variables
in the Bochner integral and using polar coordinates in a normal frame.
-/

@[expose] public section

noncomputable section
namespace PLaplace.PolarIntegral

open Bundle Manifold Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Volume.Segment
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped ContDiff Manifold ENNReal Interval

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

local instance modelMeasurable : MeasurableSpace E := borel E
local instance modelBorel : BorelSpace E := ⟨rfl⟩
local instance manifoldMeasurable : MeasurableSpace M := borel M
local instance manifoldBorel : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (x : M)

def normalExp (w : E) : M :=
  expMapIntrinsic g hg x (normalFrame g x w)

def normalDensity (w : E) : ℝ :=
  curveDensity g (intrinsicGeodesic g hg x (normalFrame g x w))
    (fun i t => Exponential.Variation.intrinsicJacobi g hg x (normalFrame g x w)
      (normalBasis g x i) t) 1

def radii (u : E) : Set ℝ :=
  {t : ℝ | 0 < t ∧ normalFrame g x (t • u) ∈ Domain.SegmentInt g hg x}

def frameRegion (R : ℝ) : Set E :=
  (normalFrame g x) ⁻¹' Domain.SegmentInt g hg x ∩ Metric.ball (0 : E) R

theorem normalExp_smul (u : E) (t : ℝ) :
    normalExp g hg x (t • u) = intrinsicGeodesic g hg x (normalFrame g x u) t := by
  rw [normalExp, map_smul, expMapIntrinsic_def, intrinsicGeodesic_smul]

theorem normalExp_continuous : Continuous (normalExp g hg x) := by
  let L : E ≃L[ℝ] E := normalFrame g x
  exact (Exponential.Intrinsic.intrinsicFiber_smooth g hg x).continuous.comp L.continuous

theorem normalDensity_nonneg (w : E) : 0 ≤ normalDensity g hg x w :=
  Real.sqrt_nonneg _

theorem normalDensity_eq (w : E) :
    normalDensity g hg x w = |(chartModelBasis E).det (normalBasis g x)| *
      Polar.expJacobianDensity g hg x (normalFrame g x w) :=
  Polar.jacobianDens_basis g hg x (normalFrame g x w) (chartModelBasis E) (normalBasis g x)

theorem normalDensity_continuous : Continuous (normalDensity g hg x) := by
  let L : E ≃L[ℝ] E := normalFrame g x
  rw [show normalDensity g hg x = fun w =>
    |(chartModelBasis E).det (normalBasis g x)| * Polar.expJacobianDensity g hg x (L w)
      from funext (normalDensity_eq g hg x)]
  exact continuous_const.mul ((Polar.expJacobian_continuous g hg x).comp L.continuous)

variable [ConnectedSpace M] {R : ℝ}

theorem radii_initial (u : E) (t : ℝ) (ht : t ∈ radii g hg x u)
    (s : ℝ) (hs : 0 < s) (hst : s ≤ t) : s ∈ radii g hg x u := by
  have hm := Domain.segmentInt_smul g hg ht.2 (div_nonneg hs.le ht.1.le)
    ((div_le_one ht.1).mpr hst)
  refine ⟨hs, ?_⟩
  rw [← map_smul, smul_smul, div_mul_cancel₀ _ ht.1.ne'] at hm
  exact hm

theorem frameRegion_measurable (R : ℝ) : MeasurableSet (frameRegion g hg x R) := by
  let L : E ≃L[ℝ] E := normalFrame g x
  have h : MeasurableSet (Domain.SegmentInt g hg x : Set E) :=
    Domain.measurableSet_segmentInt g hg x
  exact (h.preimage L.continuous.measurable).inter measurableSet_ball

variable [T2Space (TangentBundle I M)]

/-- Measure-valued change of variables. The minimizing exponential map is
injective on the chosen domain, and its image omits only a null set. -/
theorem map_volume_ball (hR : 0 < R) :
    ((volume.restrict (frameRegion g hg x R)).withDensity
      (fun w => ENNReal.ofReal (normalDensity g hg x w))).map (normalExp g hg x) =
      (riemannianVolumeMeasure I M g).restrict (Metric.ball x R) := by
  let F : E → M := fun v => expMapIntrinsic g hg x (show TangentSpace I x from v)
  let L : E ≃L[ℝ] E := normalFrame g x
  let K : Set E := Domain.SegmentInt g hg x ∩ Domain.gBall g x R
  have hK : MeasurableSet K :=
    (Domain.measurableSet_segmentInt g hg x).inter (Domain.measurableSet_gBall g x R)
  have hinj : InjOn F K := (Domain.exp_inj_segmentInt g hg x).mono inter_subset_left
  have hF : Measurable F := (Exponential.Intrinsic.intrinsicFiber_smooth g hg x).continuous.measurable
  have hpre : L ⁻¹' K = frameRegion g hg x R := by
    change ((normalFrame g x) ⁻¹' Domain.SegmentInt g hg x) ∩
      ((normalFrame g x) ⁻¹' Domain.gBall g x R) = _
    rw [Ball.preimage_gBall]
    rfl
  have hball : {y : M | riemannianEDist I x y < ENNReal.ofReal R} = Metric.ball x R := by
    ext y
    rw [mem_ofPred_eq, ← IsRiemannianManifold.out, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hR, dist_comm, Metric.mem_ball]
  have hsub : F '' K ⊆ Metric.ball x R := by
    rw [← hball]
    rintro _ ⟨v,hv,rfl⟩
    have hvD := Domain.segmentInt_subset g hg x hv.1
    have hfin : riemannianEDist I x (F v) ≠ ⊤ := Exponential.riemannianEDist_ne_top x _
    change riemannianEDist I x (F v) < ENNReal.ofReal R
    rw [← ENNReal.ofReal_toReal hfin, ← (Domain.mem_segmentDom (I := I)).mp hvD]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 hv.2
  have hae : Metric.ball x R =ᵐ[riemannianVolumeMeasure I M g] F '' K := by
    rw [ae_eq_set]
    constructor
    · rw [← hball]
      exact Polar.segmentBall_complement_volume_zero g hg x hR
    rw [sdiff_eq_empty.mpr hsub, measure_empty]
  rw [Measure.restrict_congr_set hae]
  ext1 s hs
  have hN := (normalExp_continuous g hg x).measurable
  rw [Measure.map_apply hN hs, withDensity_apply _ (hN hs),
    Measure.restrict_restrict (hN hs), Measure.restrict_apply hs, ← image_preimage_inter]
  have hA := (hF hs).inter hK
  have ha := (Polar.riemVol_exp_image_eq g hg x hA (hinj.mono inter_subset_right)).trans
    (Ball.expJacobian_normal_int g hg x (F ⁻¹' s ∩ K))
  have hp : (normalFrame g x) ⁻¹' (F ⁻¹' s ∩ K) =
      normalExp g hg x ⁻¹' s ∩ frameRegion g hg x R := by
    change (normalExp g hg x ⁻¹' s) ∩ (L ⁻¹' K) = _
    rw [hpre]
  rw [← hp]
  exact ha.symm

/-- Both integrability and equality of the signed integrals follow from
the measure identity. -/
theorem ball_integral_normal (hR : 0 < R) {f : M → ℝ}
    (hf : IntegrableOn f (Metric.ball x R) (riemannianVolumeMeasure I M g)) :
    let G := fun w => normalDensity g hg x w * f (normalExp g hg x w)
    IntegrableOn G (frameRegion g hg x R) volume ∧
      (∫ y in Metric.ball x R, f y ∂riemannianVolumeMeasure I M g) =
        ∫ w in frameRegion g hg x R, G w := by
  have hN := (normalExp_continuous g hg x).measurable
  have hD := (normalDensity_continuous g hg x).measurable.ennreal_ofReal
  have hfin : ∀ᵐ w ∂volume.restrict (frameRegion g hg x R),
      ENNReal.ofReal (normalDensity g hg x w) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  rw [IntegrableOn, ← map_volume_ball g hg x hR] at hf
  constructor
  · have hi := (integrable_withDensity_iff_integrable_smul' hD hfin).mp (hf.comp_measurable hN)
    simpa only [IntegrableOn, Function.comp_apply, ENNReal.toReal_ofReal (normalDensity_nonneg g hg x _),
      smul_eq_mul] using hi
  rw [← map_volume_ball g hg x hR, integral_map hN.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hD hfin]
  simp only [ENNReal.toReal_ofReal (normalDensity_nonneg g hg x _), smul_eq_mul]

/-- Polar coordinates for a signed integrable function. The upper limit is
the ball radius, and the indicator cuts off the ray at the cut locus. -/
theorem ball_integral_polar (hR : 0 < R) {f : M → ℝ}
    (hf : IntegrableOn f (Metric.ball x R) (riemannianVolumeMeasure I M g)) :
    (∫ y in Metric.ball x R, f y ∂riemannianVolumeMeasure I M g) =
      ∫ u : Metric.sphere (0 : E) 1,
        (∫ r in (0:ℝ)..R, (radii g hg x u.1).indicator (fun t =>
          (t ^ (Module.finrank ℝ E - 1) * normalDensity g hg x (t • u.1)) *
            f (normalExp g hg x (t • u.1))) r)
        ∂(volume : Measure E).toSphere := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  obtain ⟨hi,he⟩ := ball_integral_normal g hg x hR hf
  rw [he, setIntegral_polar volume _ (frameRegion_measurable g hg x R) _ hi]
  apply integral_congr_ae
  refine .of_forall fun u => ?_
  let m := Module.finrank ℝ E - 1
  let G := fun w => normalDensity g hg x w * f (normalExp g hg x w)
  let J := (radii g hg x u.1).indicator (fun t =>
    (t ^ m * normalDensity g hg x (t • u.1)) * f (normalExp g hg x (t • u.1)))
  calc
    _ = ∫ t in Ioi (0:ℝ), t ^ m • (frameRegion g hg x R).indicator G (t • u.1) :=
      integral_ioiPow m (fun t => (frameRegion g hg x R).indicator G (t • u.1))
    _ = ∫ t in Ioi (0:ℝ), (Ioo 0 R).indicator J t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      have hh : t • u.1 ∈ frameRegion g hg x R ↔
          t ∈ radii g hg x u.1 ∧ t ∈ Ioo 0 R := by
        simp only [frameRegion, radii, mem_inter_iff, mem_preimage, mem_ofPred_eq,
          Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht'.le,
          mem_sphere_zero_iff_norm.mp u.2, mul_one, mem_Ioo, ht', true_and]
      by_cases hs : t ∈ radii g hg x u.1 <;> by_cases hI : t ∈ Ioo 0 R <;>
        simp [J, G, hh, hs, hI, mul_assoc]
    _ = ∫ t in Ioo (0:ℝ) R, J t := by
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    _ = _ := by
      change _ = ∫ t in (0:ℝ)..R, J t
      rw [intervalIntegral.integral_of_le hR.le]
      exact setIntegral_congr_set Ioo_ae_eq_Ioc

end PLaplace.PolarIntegral
