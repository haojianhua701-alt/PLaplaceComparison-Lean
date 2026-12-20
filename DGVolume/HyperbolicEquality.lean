module

public import GlobalRigidity
public import RigidityMetric

/-! # Hyperbolic metric and sharp equality for a manifold solution -/

@[expose] public section
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.Existence PLaplace.WeakRay PLaplace.PolarIntegral PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide PLaplace.Hyperbolic PLaplace.Continuation
open PLaplace.Rigidity PLaplace.Flux
open DifferentialGeometry.Geometry.Curvature
open scoped InnerProductSpace Manifold ContDiff ENNReal NNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u : M → ℝ} {K p l : ℝ} {m : ℕ} {f : ℝ → ℝ}

local instance modelBorel : MeasurableSpace M := borel M
local instance modelIsBorel : BorelSpace M := ⟨rfl⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

variable (I) in
def HyperbolicMetric (u : M → ℝ) (U : ℝ → ℝ) (K : ℝ) : Prop :=
  let v := radius U ∘ u
  ∃ o, ∃ e : Diffeomorph 𝓘(ℝ,E) I E M ∞, e 0 = o ∧
    {y | mgradient I u y ≠ 0} = {o}ᶜ ∧
    (∀ x, v x = dist o x) ∧ (∀ x, u x = U (dist o x)) ∧
    (∀ z, v (e z) = ‖z‖) ∧
    (∀ w : E, ‖mfderiv 𝓘(ℝ,E) I e 0 w‖ = ‖w‖) ∧
    ∀ θ : ℝ → E, ContDiff ℝ ∞ θ → (∀ s, ‖θ s‖ = 1) → ∀ t : ℝ, 0 < t →
      let F := fun (s r : ℝ) => e (r • θ s)
      let J := fun r => curveVelocity I (fun s => F s r) 0
      ‖curveVelocity I (F 0) t‖ = 1 ∧ ⟪curveVelocity I (F 0) t,J t⟫_ℝ = 0 ∧
        ‖J t‖^2 = S K t ^ 2 * ‖deriv θ 0‖^2

omit [MeasurableSpace E] [BorelSpace E] in
theorem PolarConclusion.metric {U : ℝ → ℝ}
    (hn : 2 ≤ Module.finrank ℝ E) (hk : 0 < K)
    (ha : PolarConclusion I u U K) :
    HyperbolicMetric I u U K := by
  let v := radius U ∘ u
  obtain ⟨o,hR,hd,hprof,hs⟩ := ha
  have hs' (x : M) (hx : x ≠ o) : ContMDiffAt I 𝓘(ℝ) 2 v x ∧ System I K v x :=
    ⟨(hs x hx).1,(hs x hx).2.1⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨⟨e,he⟩,hlen⟩ := global_polar hk hd hs'
  refine ⟨o,e,?_,hR,hd,hprof,?_,?_,?_⟩
  · rw [he,polar_zero]
  · rw [he]
    exact hlen
  · rw [he]
    exact polar_at_origin
  · rw [he]
    exact fun _ hθ hunit _ ht => angular_metric hk hd hs' hθ hunit ht

theorem sharp_and_hyperbolic (hn : 2 ≤ Module.finrank ℝ E)
    (hdim : m = Module.finrank ℝ E - 1)
    (hp : 1 < p) (hK : 0 < K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
        ((m:ℝ) * (-(K^2))))
    (hc : ContinuousOn f (Ici 0)) (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (hfm : MonotoneOn f (Ici 0))
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hl : 0 ≤ l) (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hg : (∃ σ L : ℝ, 0 ≤ σ ∧ (∀ s > σ, s * deriv f s ≤ L * f s) ∧
        (p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)) ∨
      (p = (m:ℝ)+1 ∧ ∃ α > 0, Tendsto (fun s => deriv f s / f s) atTop (𝓝 α)) ∨
      (m:ℝ)+1 < p)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hw : SmoothWeakOn I (dV I M) univ p u f)
    (hu0 : ∀ x, 0 < u x)
    (hheight : p ≤ (Module.finrank ℝ E : ℝ) → BddAbove (range u))
    (hlog : LogCharts I p K u f)
    (hchart : Charts I u m p K (sSup (range u)) f)
    (hreg : ∀ x, mgradient I u x ≠ 0 → ContMDiffAt I 𝓘(ℝ) 3 u x)
    (heq : EqualityCharts I μ u m p K f) :
    let B := sSup (admissible m p f K)
    IsGreatest (admissible m p f K) B ∧
    ∃ U Y, Radial m p (S K) f U Y ∧ U 0 = B ∧
      (∀ x, u x ≤ B ∧ ‖mgradient I u x‖ ≤ Y (radius U (u x))) ∧
      (∀ x y, |radius U (u x) - radius U (u y)| ≤ dist x y) ∧
      GreenOn I u U Y f m p K ∧
      (3 ≤ Module.finrank ℝ E → Normal.Comparisons I u U Y f p K) ∧
      (∀ z, u z = B ∨ ‖mgradient I u z‖ = Y (radius U (u z)) →
        HyperbolicMetric I u U K ∧ ∀ x, ‖mgradient I u x‖ = Y (radius U (u x))) := by
  obtain ⟨hmax,U,Y,h,h0,hs,hd,hg',hcomp,he⟩ := global_rigidity hn hdim hp hK hRic hc
    hf hpos hfm hlim hl hle hO ht hg hu hw hu0 hheight hlog hchart hreg heq
  refine ⟨hmax,U,Y,h,h0,hs,hd,hg',hcomp,?_⟩
  intro z hz
  obtain ⟨ha,hall⟩ := he z hz
  exact ⟨ha.metric hn hK,hall⟩

end PLaplace.VolumeTransfer
end
