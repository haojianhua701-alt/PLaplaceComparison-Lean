module

public import ContinuationSharp
public import LocalDropGlobal
public import FactorComparison
public import ContactBall
public import RadialConstants

/-!
# Global application

The chart requirements are displayed in the audit. Neither a model
height nor either sharp inequality is an input. In the superdimensional
range the proof also obtains boundedness directly from the weak equation.
-/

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
open scoped Manifold ContDiff ENNReal NNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u : M → ℝ} {K p l : ℝ} {m : ℕ} {f : ℝ → ℝ}

local instance boundBorel : MeasurableSpace M := borel M
local instance boundIsBorel : BorelSpace M := ⟨rfl⟩

theorem global_comparison (hn : 2 ≤ Module.finrank ℝ E)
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
    (hchart : Charts I u m p K (sSup (range u)) f) :
    let B := sSup (admissible m p f K)
    let c := p / (((m:ℝ)+1)*(p-1))
    IsGreatest (admissible m p f K) B ∧
    ∃ U Y, Radial m p (Flux.S K) f U Y ∧ U 0 = B ∧
      (∀ x, u x ≤ B ∧ ‖mgradient I u x‖ ≤ Y (radius U (u x))) ∧
      (∀ x y, |radius U (u x) - radius U (u y)| ≤ dist x y) ∧
      (∀ o, u o = B ∨ ‖mgradient I u o‖ = Y (radius U (u o)) →
        ∃ x : M, 0 < ‖mgradient I u x‖ ∧ ‖mgradient I (radius U ∘ u) x‖ = 1) ∧
      (3 ≤ Module.finrank ℝ E → Normal.Comparisons I u U Y f p K) ∧
      IsLeast {t : ℝ | ∀ V Z, Radial m p (Flux.S K) f V Z →
        ∀ r ≥ 0, Z r ^ p ≤ t * (∫ s in V r..B, f s)} c ∧
      (∀ x, ‖mgradient I u x‖ ^ p ≤ c * (∫ s in u x..B, f s) ∧
        (‖mgradient I u x‖ ^ p = c * (∫ s in u x..B, f s) ↔ u x = B)) ∧
      ∃ L : ℝ, IsLeast {t : ℝ | ∀ V Z, Radial m p (Flux.S K) f V Z →
        ∀ r > 0, Z r / V r ≤ t} L ∧ ∀ x, ‖mgradient I u x‖ / u x ≤ L := by
  dsimp only
  subst m
  let m := Module.finrank ℝ E - 1
  let B := sSup (admissible m p f K)
  let c := p / (((m:ℝ)+1)*(p-1))
  have hm : 0 < m := by unfold m; omega
  have hmono := hfm.mono Ioi_subset_Ici_self
  have hb : BddAbove (range u) ∧ ∃ C ≥ 0, ∀ x, ‖mgradient I u x‖ ≤ C * u x ^ (1/p) := by
    rcases lt_or_ge (Module.finrank ℝ E : ℝ) p with h|h
    · exact global_super_gradient hn h hK hRic hpos hmono ht hlim hu hw hu0 hlog
    exact ⟨hheight h,bounded_gradient hp hK.le hpos hmono hlim hu hu0 (hheight h) hlog⟩
  obtain ⟨hbd,C,hC,hgrad⟩ := hb
  have hw' := extend_dV hw isOpen_univ hp hu.contMDiffOn
  have hball := ballComparison_of_ricci hn hp hK hRic (fun x => hpos _ (hu0 x)) hu hw'
  have hsp (x : M) (r : ℝ) (hr : 0 < r) : (sphere x r).Nonempty :=
    ball_sphere_nonempty x hr hu.contMDiffOn (smooth_weak_restrict hw _)
      (fun y _ => hpos _ (hu0 y)) hr (by linarith)
  obtain ⟨hmax,q,he,hk,hq,hU,hs,hd⟩ := sharp_from_charts hm hp hK hc hf hpos hfm
    hlim hle hO ht hg (hu.mdifferentiable (by simp)) hu0 hbd hC hgrad hchart hball hsp
  have hrad : Radial m p (Flux.S K) f q.U q.Y := by
    have h := q.branch.entire hU
    rwa [hk,he,weight_hyperbolic hK] at h
  have h0 : q.U 0 = B := q.initial.trans hq
  have hrange (x : M) : u x ∈ Ioc 0 (q.U 0) := ⟨hu0 x,(hs x).1.trans_eq h0.symm⟩
  obtain ⟨V,Z,_,_,hopt,heq,hL⟩ := radial_constants hm hp hK hf hpos hmono hlim hl hle hO ht hg
  refine ⟨hmax,q.U,q.Y,hrad,h0,hs,hd,?_,?_,hopt,?_,?_⟩
  · intro o ho
    exact regular_contact_of_distance hn hK hRic hu hw' hrad hrange hd
      (ho.imp_left fun h => h.trans h0.symm)
  · intro hn'
    exact Normal.comparisons_of_distance hn' hrad hK hf hu hrange hd
  · intro x
    obtain ⟨hr,hrx⟩ := radius_right (hrange x) q.cont (tendsto_zero hrad hK)
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (hs x).2 (zero_le_one.trans hp.le)
    have h2 := hopt.1 _ _ hrad _ hr
    rw [hrx] at h2
    refine ⟨h1.trans h2,?_,?_⟩
    · intro h
      have hh := h2.antisymm (h.symm.trans_le h1)
      have hiff := heq _ _ hrad _ hr
      rw [hrx] at hiff
      have hz := (hiff.mp hh).2
      exact hrx.symm.trans ((congrArg q.U hz).trans h0)
    intro hx
    have hz : radius q.U (u x) = 0 := by
      rw [show u x = q.U 0 from hx.trans h0.symm]
      exact radius_zero (Hyperbolic.decreasing hrad hK)
    have hle' := (hs x).2
    rw [hz,q.branch.pole] at hle'
    rw [le_antisymm hle' (norm_nonneg _),Real.zero_rpow (zero_lt_one.trans hp).ne',hx,
      intervalIntegral.integral_same,mul_zero]
  refine ⟨_,hL,?_⟩
  intro x
  obtain ⟨hr,hrx⟩ := radius_right (hrange x) q.cont (tendsto_zero hrad hK)
  apply le_trans (div_le_div_of_nonneg_right (hs x).2 (hu0 x).le)
  rcases hr.eq_or_lt with hz|hz
  · have hn' := hL.1 _ _ hrad 1 one_pos
    rw [← hz,q.branch.pole,zero_div]
    exact (div_nonneg (hrad.nonneg 1 zero_le_one) (hrad.pos 1 zero_le_one).le).trans hn'
  have hn' := hL.1 _ _ hrad _ hz
  rw [hrx] at hn'
  exact hn'

end PLaplace.VolumeTransfer
end
