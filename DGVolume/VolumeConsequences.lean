module

public import VolumeAgreement
public import CriticalReduction
public import RegularSecond
public import SmoothResults

/-! # The weak formulations with the intrinsic volume -/

@[expose] public section
noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff ENNReal InnerProductSpace

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance resultBorel : MeasurableSpace M := borel M
local instance resultIsBorel : BorelSpace M := ⟨rfl⟩
local instance resultEBorel : MeasurableSpace E := borel E
local instance resultEIsBorel : BorelSpace E := ⟨rfl⟩


open Metric TopologicalSpace
variable [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LindelofSpace M]

theorem intrinsic_of_smooth {Ω : Set M} {u : M → ℝ} {f : ℝ → ℝ} {p : ℝ}
    (ho : IsOpen Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hp : 1 < p)
    (hw : SmoothWeakOn I (dV I M) Ω p u f) :
    Intrinsic.Weak I Ω p u f := by
  have he := extend_dV hw ho hp hu
  rw [volume_agreement I M] at he
  exact he

theorem regular_weak_second_dV {x : M} {Ω : Set M} {u : M → ℝ} {f : ℝ → ℝ} {p : ℝ}
    (ho : IsOpen Ω) (hx : x ∈ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : SmoothWeakOn I (dV I M) Ω p u f)
    (hf : ContDiffAt ℝ 1 f (u x)) (hp : 1 < p) (hreg : mgradient I u x ≠ 0) :
    let e := extChartAt I x
    let U := u ∘ e.symm
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ closedBall (e x) (2*r) ⊆ e.target ∧
      ∀ v w : E, ∃ g : Lp ℝ 2 (μ.restrict (ball (e x) r)),
        ‖g‖ ≤ Real.sqrt (C * ‖v‖^2 * ‖w‖^2) ∧
        TauCeti.HasWeakLineDerivOn μ (⟨ball (e x) r,isOpen_ball⟩ : Opens E)
          (fun y => fderiv ℝ U y w) g v := by
  rw [volume_agreement I M] at hw
  exact Regular.regular_weak_second ho hx hu hw hf hp hreg

end PLaplace.VolumeTransfer
end

/-! # Critical normalization with the geometric weak formulation -/


attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.Existence PLaplace.WeakRay PLaplace.PolarIntegral PLaplace.Manuscript
open PLaplace.Continuation
open PLaplace.Flux
open DifferentialGeometry.Geometry.Curvature
open scoped InnerProductSpace Manifold ContDiff ENNReal NNReal Interval

universe v
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type v} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u : M → ℝ} {K p l : ℝ} {m : ℕ} {f : ℝ → ℝ}

local instance sharpBorel : MeasurableSpace M := borel M
local instance sharpIsBorel : BorelSpace M := ⟨rfl⟩

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [LindelofSpace M]

theorem critical_on_manifold {χ C a b : ℝ} (hn : 2 ≤ Module.finrank ℝ E)
    (hdim : Module.finrank ℝ E = m+1) (hp : 1 < p) (hpn : p < (m:ℝ)+1)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M) 0)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hw : SmoothWeakOn I (dV I M) univ p u f)
    (hu0 : ∀ x, 0 < u x) (hbd : BddAbove (range u))
    (hf : ContinuousOn f (Ici 0)) (hc : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (hmon : MonotoneOn f (Ici 0))
    (hpo : ∀ s ∈ Ioc 0 (sSup (range u)), s*f s ≤
      (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x))
    (hχ : 1 < χ) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hshift : Selection.ShiftCharts m p χ C a b 0 u (fun x => ‖mgradient I u x‖) f univ)
    (hforms : Selection.BallForms.{v} m p) :
    let q := ((m:ℝ)+1)*p/((m:ℝ)+1-p)
    ∃ c > 0, (∀ s ∈ Ioc 0 (sSup (range u)), f s = c*s^(q-1)) ∧
      let t := c ^ (1/(q-p))
      NoncompactSpace M ∧ 0 < t ∧ (∀ x, 0 < (t • u) x) ∧
        ContMDiff I 𝓘(ℝ) 1 (t • u) ∧ BddAbove (range (t • u)) ∧
        sSup (range (t • u)) = t * sSup (range u) ∧
        Intrinsic.Weak I univ p (t • u) (fun s => s^(q-1)) := by
  have hd : Selection.ManifoldData m p χ C a b 0 u
      (fun x => ‖mgradient I u x‖) f univ := by
    refine ⟨isOpen_univ,fun x _ => hu0 x,hshift,E,H,inferInstance,inferInstance,inferInstance,
      inferInstance,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,hdim,?_,hu.contMDiffOn,hw,rfl⟩
    rw [zero_pow (by decide : 2 ≠ (0:ℕ)),neg_zero,mul_zero]
    exact fun x _ => hRic x
  have hq : p < ((m:ℝ)+1)*p/((m:ℝ)+1-p) := by
    apply (lt_div_iff₀ (sub_pos.mpr hpn)).mpr
    nlinarith [sq_pos_of_pos (zero_lt_one.trans hp)]
  obtain ⟨c,hc',he⟩ := Selection.critical_power (by omega : 0 < m) hp hpn hχ hC ha hb
    hd hbd hf hc hpos hmon hpo hforms
  have hw' := intrinsic_of_smooth isOpen_univ hu.contMDiffOn hp hw
  exact ⟨c,hc',he,Intrinsic.critical_normalization hw' hu0 hu hbd hc' hq he⟩

end PLaplace.VolumeTransfer
end
