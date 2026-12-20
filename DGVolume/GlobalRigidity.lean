module

public import GlobalComparison
public import ContactPropagation
public import RigidityRadial
public import FactorGreen

/-! # From equality in either comparison to the pole and intrinsic Hessian -/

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

local instance eqnBorel : MeasurableSpace M := borel M
local instance eqnIsBorel : BorelSpace M := ⟨rfl⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

variable (I) in
def EqualityCharts (μ : Measure E) (u : M → ℝ) (m : ℕ) (p K : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ U Y, Radial m p (S K) f U Y → U 0 = sSup (admissible m p f K) →
    ∀ a, mgradient I u a ≠ 0 →
      Patches I μ (Fin m)
        (connectedComponentIn {y | mgradient I u y ≠ 0} a) (radius U ∘ u) U f p

variable (I) in
def PolarConclusion (u : M → ℝ) (U : ℝ → ℝ) (K : ℝ) : Prop :=
  let v := radius U ∘ u
  ∃ o, {y | mgradient I u y ≠ 0} = {o}ᶜ ∧
    (∀ x, v x = dist o x) ∧ (∀ x, u x = U (dist o x)) ∧
    ∀ x, x ≠ o → ContMDiffAt I 𝓘(ℝ) 2 v x ∧ System I K v x ∧
      ricciTensor (bundleMetric I M) x (mgradient I v x) (mgradient I v x) =
        -((Module.finrank ℝ E - 1 : ℕ) : ℝ)*K^2

theorem global_rigidity (hn : 2 ≤ Module.finrank ℝ E)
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
        PolarConclusion I u U K ∧ ∀ x, ‖mgradient I u x‖ = Y (radius U (u x))) := by
  dsimp only
  obtain ⟨hmax,U,Y,h,h0,hs,hd,hc',hcomp,_⟩ := global_comparison hn hdim hp hK hRic hc
    hf hpos hfm hlim hl hle hO ht hg hu hw hu0 hheight hlog hchart
  refine ⟨hmax,U,Y,h,h0,hs,hd,green_from_distance h hK hu hw hd,hcomp,?_⟩
  intro z hz
  obtain ⟨a,ha,he⟩ := hc' z hz
  have ha' := norm_pos_iff.mp ha
  have hm : 0 < m := by omega
  let : NeZero m := ⟨hm.ne'⟩
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let v := radius U ∘ u
  let R := {y | mgradient I u y ≠ 0}
  let O := connectedComponentIn R a
  have hR : IsOpen R := by
    simpa only [R,norm_pos_iff] using
      isOpen_lt (continuous_const (y := (0:ℝ))) (continuous_norm_mgradient hu)
  have ho : IsOpen O := hR.connectedComponentIn
  have hsR : O ⊆ R := connectedComponentIn_subset R a
  have haO : a ∈ O := mem_connectedComponentIn (F := R) ha'
  have hrange (x : M) : u x ∈ Ioc 0 (U 0) := ⟨hu0 x,(hs x).1.trans_eq h0.symm⟩
  have hr (x : M) : 0 ≤ v x ∧ U (v x) = u x :=
    radius_right (hrange x) h.cu (tendsto_zero h hK)
  have hv : Continuous v := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    exact hd x y
  have hf' : ContDiffOn ℝ 1 f (Ioi 0) := hf.of_le (by norm_num)
  have hv' (x : M) (hx : x ∈ O) : ContMDiffAt I 𝓘(ℝ) 3 v x ∧ 0 < v x := by
    have hnr := norm_pos_iff.mpr (show mgradient I u x ≠ 0 from hsR hx)
    have hi : u x ∈ Ioo 0 (U 0) := by
      refine ⟨hu0 x,(hrange x).2.lt_of_ne ?_⟩
      intro hux
      have hc₀ := (hs x).2
      rw [hux,radius_zero (Hyperbolic.decreasing h hK),h.pole] at hc₀
      exact hnr.not_ge hc₀
    exact ⟨(Normal.radius_smooth h hK hf' hi).contMDiffAt.comp x (hreg x (hsR hx)),
      (Green.radius_spec h hK hi).1⟩
  have hw' : ContinuousOn (lengthSq I v) O := by
    have hu' : ContMDiffOn I 𝓘(ℝ) 1 v O := by
      intro x hx
      exact ((hv' x hx).1.contMDiffWithinAt).of_le (by norm_num)
    exact (continuousOn_norm_mgradient ho hu').pow 2
  have hle' (x : M) (hx : x ∈ O) : lengthSq I v x ≤ 1 := by
    have h1 := Segment.gradient_le_one ((hv' x hx).1.mdifferentiableAt (by norm_num)) hd
    exact pow_le_one₀ (norm_nonneg _) h1
  have h' : Radial (Fintype.card (Fin m)) p (S K) f U Y := by
    simpa only [Fintype.card_fin] using h
  have hi (y : M) (_ : y ∈ O) (ξ : TangentSpace I y) :
      -(Fintype.card (Fin m):ℝ)*K^2 * (bundleMetric I M).inner y ξ ξ ≤
        ricciTensor (bundleMetric I M) y ξ ξ := by
    rw [Fintype.card_fin,neg_mul,← mul_neg]
    exact hRic _ _
  have hsys := component_system ho isPreconnected_connectedComponentIn h' hK hf' hv'
    hw' hle' hi (heq U Y h h0 a ha') haO he
  have hup : u = U ∘ v := funext fun x => (hr x).2.symm
  obtain ⟨o,hOo,hdist,hprof⟩ :=
    single_pole hn hK h hu hv (fun x => (hr x).1) hup ha'
      (fun x hx => ⟨(hv' x hx).1.of_le (by norm_num),(hv' x hx).2,(hsys x hx).1⟩)
  have hx0 : v o = 0 := by rw [hdist,dist_self]
  have hy0 : Y (v o) = 0 := by rw [hx0,h.pole]
  have hg0 : ‖mgradient I u o‖ = 0 := ((hs o).2.trans_eq hy0).antisymm (norm_nonneg _)
  have hR' : R = {o}ᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy he'
      have he'' : y = o := he'
      subst y
      exact (show mgradient I u o ≠ 0 from hy) (norm_eq_zero.mp hg0)
    rw [← hOo]
    exact hsR
  refine ⟨⟨o,hR',hdist,hprof,?_⟩,?_⟩
  · intro x hx
    have hxO : x ∈ O := by change x ∈ connectedComponentIn R a; rw [hOo]; exact hx
    obtain ⟨hsy,hri⟩ := hsys x hxO
    rw [Fintype.card_fin,hdim] at hri
    exact ⟨(hv' x hxO).1.of_le (by norm_num),hsy,hri⟩
  intro x
  by_cases hx : x = o
  · subst x
    exact hg0.trans hy0.symm
  have hxO : x ∈ O := by change x ∈ connectedComponentIn R a; rw [hOo]; exact hx
  have h1 := (hsys x hxO).1.1
  have h2 := (hv' x hxO).2
  change ‖mgradient I u x‖ = Y (v x)
  conv_lhs => rw [hup]
  rw [mgradient_comp_hasDerivAt (h.du _ h2) ((hv' x hxO).1.mdifferentiableAt (by norm_num)),
    norm_smul,h1,mul_one,Real.norm_eq_abs,abs_neg,abs_of_pos (Hyperbolic.speed_pos h hK h2)]

/-- In the superdimensional regime there is no a priori boundedness
requirement, and the growth condition at infinity is just divergence of H. -/
theorem super_rigidity (hn : 2 ≤ Module.finrank ℝ E)
    (hdim : m = Module.finrank ℝ E - 1)
    (hpn : (Module.finrank ℝ E : ℝ) < p) (hK : 0 < K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
        ((m:ℝ) * (-(K^2))))
    (hc : ContinuousOn f (Ici 0)) (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (hfm : MonotoneOn f (Ici 0))
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hl : 0 ≤ l) (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hw : SmoothWeakOn I (dV I M) univ p u f)
    (hu0 : ∀ x, 0 < u x)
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
        PolarConclusion I u U K ∧ ∀ x, ‖mgradient I u x‖ = Y (radius U (u x))) := by
  have hn' : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hp : 1 < p := by linarith
  have hdim' : (m:ℝ)+1 = (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (show m + 1 = Module.finrank ℝ E by omega)
  exact global_rigidity hn hdim hp hK hRic hc hf hpos hfm hlim hl hle hO ht
    (Or.inr (Or.inr (hdim'.trans_lt hpn))) hu hw hu0 (fun h => (hpn.not_ge h).elim)
    hlog hchart hreg heq

end PLaplace.VolumeTransfer
end
