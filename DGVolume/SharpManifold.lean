module

public import HyperbolicEquality
public import UnscaledCharts
public import SourceBounds

/-! # Gradient comparison and equality from local input data -/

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

universe v
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type v} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u : M → ℝ} {K p l : ℝ} {m : ℕ} {f : ℝ → ℝ}

local instance sharpLocalBorel : MeasurableSpace M := borel M
local instance sharpLocalIsBorel : BorelSpace M := ⟨rfl⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem comparison_from_local {χ C a b : ℝ} (hn : 2 ≤ Module.finrank ℝ E)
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
      (m:ℝ)+1 < p)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hw : SmoothWeakOn I (dV I M) univ p u f)
    (hu0 : ∀ x, 0 < u x)
    (hχ : 1 < χ) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hforms : Selection.BallForms.{v} m p)
    (hshift : Selection.ShiftCharts m p χ C a b K u (fun x => ‖mgradient I u x‖) f univ)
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
  have hm : 0 < m := by omega
  have hdata : Selection.ManifoldData m p χ C a b K u
      (fun x => ‖mgradient I u x‖) f univ := by
    refine ⟨isOpen_univ,fun x _ => hu0 x,hshift,E,H,inferInstance,inferInstance,inferInstance,
      inferInstance,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,by omega,fun x _ => hRic x,hu.contMDiffOn,hw,rfl⟩
  have hlog : LogCharts I p K u f := by
    have hch0 := hshift 0 le_rfl
    simp only [add_zero,sub_zero] at hch0
    refine ⟨χ,C,a,b,hχ,hC,ha,hb,?_⟩
    intro x hx hk
    rw [← hdim]
    exact hch0 x hx hk (subset_univ _)
  have hbd : BddAbove (range u) := by
    rcases hg with ⟨σ,L,hσ,hd,hsub⟩|hs
    · exact Selection.bounded_from_source hm hp hχ hC ha hb hforms hdata hK.le hc hf
        hpos hfm hlim ht hσ hd hsub
    have hd : (Module.finrank ℝ E : ℝ) = (m:ℝ)+1 := by
      exact_mod_cast (show Module.finrank ℝ E = m+1 by omega)
    subst m
    exact (global_super_gradient hn (hd.trans_lt hs) hK hRic hpos
      (hfm.mono Ioi_subset_Ici_self) ht hlim hu hw hu0 hlog).1
  have hchart : Charts I u m p K (sSup (range u)) f := by
    intro q hq hk t htc htr
    exact hdata.whole_balls hK hp (hf.of_le (by norm_num)) hbd hforms hq hk htc htr
  exact sharp_and_hyperbolic hn hdim hp hK hRic hc hf hpos hfm hlim hl hle hO ht
    (hg.imp_right Or.inr) hu hw hu0 (fun _ => hbd) hlog hchart hreg heq

end PLaplace.VolumeTransfer
end
