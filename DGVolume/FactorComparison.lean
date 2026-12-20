module

public import FactorLength
public import NormalExtension

@[expose] public section

/-! # Conformal comparison in an adapted frame at a regular point

The inverse radius is constructed from the flux profile at each interior
height. The distance estimate controls its manifold differential. Only the
local regularity and the weak equation in the chosen chart are used in
passing to the coordinate curvature calculations.
-/

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology Flux Hyperbolic Phase Conformal LocalData MeasureTheory Measure
open scoped Classical

private theorem radius_step {m : ℕ} {p K s : ℝ} {U f Y : ℝ → ℝ}
    (h : Radial m p (S K) f U Y) (hk : 0 < K) (hs : s ∈ Ioo 0 (U 0))
    (n : ℕ) (hv : ContDiffAt ℝ n (radius U) s)
    (hu : ContDiffAt ℝ (n+1 : ℕ) U (radius U s)) :
    ContDiffAt ℝ (n+1 : ℕ) (radius U) s := by
  have hu' : ContDiffAt ℝ n (deriv U) (radius U s) := part_regularAt (n := n) hu 1
  have hn : deriv U (radius U s) ≠ 0 := by
    have hp := (Green.radius_spec h hk hs).1
    rw [(h.du _ hp).deriv]
    exact (neg_neg_of_pos (speed_pos h hk hp)).ne
  apply (contDiffAt_succ_iff_hasFDerivAt (n := n)).mpr
  refine ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (deriv U (radius U x))⁻¹,
    ⟨Ioo 0 (U 0),isOpen_Ioo.mem_nhds hs,?_⟩,?_⟩
  · intro t ht
    have hd : HasDerivAt (radius U) (deriv U (radius U t))⁻¹ t := by
      rw [(h.du _ (Green.radius_spec h hk ht).1).deriv]
      exact Green.radius_derivative h hk ht
    exact hd.hasFDerivAt
  · exact contDiffAt_const.smulRight ((hu'.comp s hv).inv hn)

theorem radius_smooth {m : ℕ} {p K s : ℝ} {U f Y : ℝ → ℝ}
    (h : Radial m p (S K) f U Y) (hk : 0 < K) (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hs : s ∈ Ioo 0 (U 0)) : ContDiffAt ℝ 3 (radius U) s := by
  have hr : ContDiffAt ℝ 0 (radius U) s := contDiffAt_zero.mpr
    ⟨Ioo 0 (U 0),isOpen_Ioo.mem_nhds hs,
      fun _ ht => (Green.radius_derivative h hk ht).continuousAt.continuousWithinAt⟩
  have hu := profile_smooth h hk (Green.radius_spec h hk hs).1 hf
  have h₁ := radius_step h hk hs 0 hr (hu.of_le (by norm_num))
  have h₂ := radius_step h hk hs 1 h₁ (hu.of_le (by norm_num))
  exact radius_step h hk hs 2 h₂ hu

namespace LocalData
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "N" => (Fintype.card (Option ι) : ℝ)

/-- In the chosen frame the first vector is the normalized gradient.
Each curvature is computed from the metric coefficients and derivatives. -/
def FactorBounds (d : LocalData ι E) (U f : ℝ → ℝ) (p K : ℝ) : Prop :=
  (∀ ω, ContDiffOn ℝ 2 ω (Ioi 0) →
    (∀ x > 0, radial N p ((N-1)*(C K x / S K x)) (deriv ω x)
      (deriv (deriv ω) x) ≤ 0) →
    (∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x)) →
    let t := d.V d.x
    let δ := Real.exp (2*ω t) * d.rescaledNormal p (ω ∘ d.V) - d.schoutenNormal p
    let B := source p U f t
    let D := -deriv ω t * B * (d.W d.x)^(1-p/2) * (1-(d.W d.x)^(p/2))
    0 ≤ D ∧ D ≤ δ ∧
      (δ = 0 ↔ d.W d.x = 1 ∧ radial N p ((N-1)*(C K t / S K t)) (deriv ω t)
        (deriv (deriv ω) t) = 0) ∧
      ((3*N-4)/(2*N-3) ≤ p → p ≤ N →
        let A := -((N+p-2)/2*K^2) / Real.exp (2*ω t)
        A ≤ d.rescaledNormal p (ω ∘ d.V) ∧
        (d.rescaledNormal p (ω ∘ d.V) = A → d.W d.x = 1))) ∧
  (2 < p → p ≤ N →
    let t := d.V d.x
    let κ := (N+p-2)/2*K^2
    let a := K^2 * S K t / C K t * source p U f t
    let r := (1 / C K t)^2
    let b := κ*(1+r)
    let x := minimizer p a b
    let m := sphere p a b x
    let A := d.rescaledNormal p (hemisphereLog K ∘ d.V)
    (0 < x ∧ x ≤ 1 ∧ ∀ y : ℝ, 0 < y → y ≤ 1 → m ≤ sphere p a b y) ∧
      m ≤ r * (A-κ) ∧
      (r * (A-κ) = m ↔ d.schoutenNormal p = -κ ∧ d.W d.x = x) ∧
      (2*b ≤ p*a → κ ≤ A ∧ (A = κ → d.W d.x = 1))) ∧
  (p ≤ 2 → ∀ T > d.V d.x,
    let t := d.V d.x
    let κ := (N+p-2)/2*K^2
    let r := (Real.sinh (K*T) / (C K T - C K t))^2
    let A := d.rescaledNormal p (ballLog K T ∘ d.V)
    d.schoutenNormal p + κ ≤ r * (A+κ) ∧
      (r * (A+κ) = d.schoutenNormal p + κ ↔ d.W d.x = 1) ∧
      ((3*N-4)/(2*N-3) ≤ p → -κ ≤ A))

theorem factor_bounds [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d : LocalData ι E) {μ : Measure E} [μ.IsAddHaarMeasure] {O : Set E}
    {U Y f : ℝ → ℝ} {p K : ℝ} (hn : 2 < N)
    (h : Radial (Fintype.card ι) p (S K) f U Y) (hk : 0 < K)
    (ht : 0 < d.V d.x) (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (ho : O ∈ 𝓝 d.x) (hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y)
    (he : d.WeakOn μ p (U ∘ d.V) f O) (hw : d.W d.x ≤ 1)
    (hRic : ∀ i, -(N-1) * K^2 ≤ d.coordinateRicci i i d.x) :
    d.FactorBounds U f p K := by
  refine ⟨?_,?_,?_⟩
  · intro ω hω hr hdiv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := d.weak_complete_factor hn h hk ht hf ho hsy he hw hω hr hdiv
    exact ⟨h₁,h₂,h₃,fun hp hpn => h₄ hp hpn hRic⟩
  · intro hp hpn
    exact d.weak_hemisphere hn h hk ht hf ho hsy he hw hp hpn hRic
  · intro hp T hT
    obtain ⟨h₁,h₂,h₃⟩ := d.weak_ball hn h hk ht hf ho hsy he hw hp hT
    exact ⟨h₁,h₂,fun hpp => h₃ hpp hRic⟩

end LocalData
end PLaplace.Normal
end

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology Flux Hyperbolic Phase Bundle Manifold TauCeti.Manifold
open MeasureTheory Measure
open scoped Manifold InnerProductSpace ContDiff Classical
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open PLaplace.VolumeTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

variable (I) in
/-- The comparisons include the identification of unit slope with
saturation of the original gradient estimate. The chart, its normalized
first vector and the full diagonal Ricci conversion are conclusions. -/
def Comparisons (u : M → ℝ) (U Y f : ℝ → ℝ) (p K : ℝ) : Prop :=
  ∀ x : M, mgradient I u x ≠ 0 →
    let V := radius U ∘ u
    0 < V x ∧ ‖mgradient I V x‖ ≤ 1 ∧
    (‖mgradient I V x‖ = 1 ↔ ‖mgradient I u x‖ = Y (V x)) ∧
    (ContMDiffAt I 𝓘(ℝ) 3 u x →
      ∃ d : LocalData (Fin (Module.finrank ℝ E - 1)) E, Represents I x V d ∧
        d.V d.x = V x ∧ d.W d.x = ‖mgradient I V x‖^2 ∧
        (d.W d.x = 1 ↔ ‖mgradient I u x‖ = Y (V x)) ∧
        ∃ A : AdaptedFrame I x d, d.V = V ∘ A.P ∧ U ∘ d.V = u ∘ A.P ∧
          (∀ i, d.coordinateRicci i i d.x =
            ricciTensor (bundleMetric I M) x (A.X i x) (A.X i x)) ∧
          ((∀ v, -((Module.finrank ℝ E:ℝ)-1)*K^2 * (bundleMetric I M).inner x v v ≤
              ricciTensor (bundleMetric I M) x v v) →
            ∀ [_mE : MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
              (O : Set E), O ∈ 𝓝 d.x → d.WeakOn μ p (u ∘ A.P) f O →
                d.FactorBounds U f p K))

theorem comparisons_of_distance {u : M → ℝ} {U Y f : ℝ → ℝ} {p K : ℝ}
    (hn : 3 ≤ Module.finrank ℝ E) (h : Radial (Module.finrank ℝ E - 1) p (S K) f U Y)
    (hk : 0 < K) (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hrange : ∀ x, u x ∈ Ioc 0 (U 0))
    (hdist : ∀ x y, |radius U (u x) - radius U (u y)| ≤ dist x y) :
    Comparisons I u U Y f p K := by
  intro x hreg V
  have hs : u x ∈ Ioo 0 (U 0) := by
    refine ⟨(hrange x).1,(hrange x).2.lt_of_ne ?_⟩
    intro he
    have hm : IsLocalMax (u ∘ (extChartAt I x).symm) (extChartAt I x x) := by
      filter_upwards with y
      rw [Function.comp_apply,Function.comp_apply,
        (extChartAt I x).left_inv (mem_extChartAt_source x),he]
      exact (hrange _).2
    exact chart_scalar_regular x u hreg hm.fderiv_eq_zero
  have ht : 0 < V x := (Green.radius_spec h hk hs).1
  have hy := speed_pos h hk ht
  have du := (hu x).mdifferentiableAt one_ne_zero
  have hv₀ : MDifferentiableAt I 𝓘(ℝ) V x :=
    ((Green.radius_derivative h hk hs).differentiableAt.mdifferentiableAt).comp x du
  have hw : ‖mgradient I V x‖ ≤ 1 := Segment.gradient_le_one hv₀ hdist
  have hnrm : ‖mgradient I V x‖ = ‖mgradient I u x‖ / Y (V x) :=
    Intrinsic.green_radius_norm h hk du hs
  have hcontact : ‖mgradient I V x‖ = 1 ↔ ‖mgradient I u x‖ = Y (V x) := by
    rw [hnrm,div_eq_one_iff_eq hy.ne']
  refine ⟨ht,hw,hcontact,?_⟩
  intro hux
  have hf' : ContDiffOn ℝ 1 f (Ioi 0) := hf.of_le (by norm_num)
  have hv : ContMDiffAt I 𝓘(ℝ) 3 V x :=
    (radius_smooth h hk hf' hs).contMDiffAt.comp x hux
  have hpos : 0 < ‖mgradient I V x‖ := hnrm.symm ▸ div_pos (norm_pos_iff.mpr hreg) hy
  obtain ⟨d,hr,hW,_,_⟩ := lemma_2_1_intrinsic x V (by omega) hv (norm_pos_iff.mp hpos) p h.hp
  obtain ⟨A,hv',_,_⟩ := regular_gradient_patch hr hv
  have hval : d.V d.x = V x := by rw [hv',Function.comp_apply,A.center]
  have hU : U ∘ d.V = u ∘ A.P := by
    funext z
    rw [hv',Function.comp_apply,Function.comp_apply,Function.comp_apply]
    exact (Slide.radius_right (hrange (A.P z)) h.cu (tendsto_zero h hk)).2
  have hw' : d.W d.x ≤ 1 := by rw [hW]; nlinarith only [hw,hpos]
  have hcon : d.W d.x = 1 ↔ ‖mgradient I u x‖ = Y (V x) := by
    rw [hW,← hcontact]
    constructor
    · intro he
      nlinarith only [he,hpos]
    · intro he
      rw [he,one_pow]
  refine ⟨d,hr,hval,hW,hcon,A,hv',hU,fun i => A.coordinate_ricci i i,?_⟩
  intro hRic mE bE μ hμ O hO hweak
  have hcard : Fintype.card (Option (Fin (Module.finrank ℝ E - 1))) = Module.finrank ℝ E := by
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  have hn' : 2 < (Fintype.card (Option (Fin (Module.finrank ℝ E - 1))) : ℝ) := by
    rw [hcard]
    exact_mod_cast (show 2 < Module.finrank ℝ E by omega)
  have h' : Radial (Fintype.card (Fin (Module.finrank ℝ E - 1))) p (S K) f U Y := by
    simpa only [Fintype.card_fin] using h
  have hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y := by
    filter_upwards [A.metric] with y hy' i j
    rw [hy',hy',real_inner_comm]
  rw [← hU] at hweak
  apply d.factor_bounds hn' h' hk (ht.trans_eq hval.symm) hf' hO hsy hweak hw'
  intro i
  have hi := A.metric.self_of_nhds i i
  rw [A.center,d.hG0,ite_eq_left rfl] at hi
  have hri := hRic (A.X i x)
  rw [bundleMetric_inner,← hi,mul_one] at hri
  rw [A.coordinate_ricci,hcard]
  exact hri

end PLaplace.Normal
end
