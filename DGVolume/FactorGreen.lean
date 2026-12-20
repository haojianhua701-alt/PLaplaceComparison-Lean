module

public import FactorComparison
public import SmoothResults

/-! # Green potential for the volume measure of the comparison theorem -/
@[expose] public section

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Set Filter MeasureTheory Topology TauCeti.Manifold Intrinsic
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {u φ : M → ℝ} {p : ℝ} {f a T : ℝ → ℝ} {O : Set ℝ}

section Measure
variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsLocallyFiniteMeasure μ]

/-- The chain rule works for the locally finite measure appearing in
the weak equation itself. The two correction terms are integrated
against this same measure, including at critical points. -/
private theorem transform_measure (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : WeakOn I μ univ p u f)
    (hp : 1 < p) (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hc : HasCompactSupport φ)
    (hs : ∀ x ∈ tsupport φ, u x ∈ O) (ho : IsOpen O) (ha : ContDiffOn ℝ 1 a O)
    (hT : ∀ s ∈ O, ∃ b > 0, HasDerivAt T b s ∧ b ^ (p - 1) = a s) :
    let L := fun x => ‖mgradient I (T ∘ u) x‖ ^ (p - 2) *
      ⟪mgradient I (T ∘ u) x, mgradient I φ x⟫_ℝ
    let R := fun x => (a (u x) * f (u x) - deriv a (u x) * ‖mgradient I u x‖ ^ p) * φ x
    Integrable L μ ∧ Integrable R μ ∧ (∫ x, L x ∂μ) = ∫ x, R x ∂μ := by
  let ψ := (a ∘ u) * φ
  let F := fun x => ‖mgradient I u x‖ ^ (p - 2) * ⟪mgradient I u x, mgradient I ψ x⟫_ℝ
  let G := fun x => f (u x) * ψ x
  let C := fun x => deriv a (u x) * ‖mgradient I u x‖ ^ p * φ x
  have hw' : Integrable F μ ∧ Integrable G μ ∧ (∫ x, F x ∂μ) = ∫ x, G x ∂μ := by
    have h := hw ψ (transform_test hd hφ hc hs ho ha)
    simpa only [Measure.restrict_univ] using h
  obtain ⟨hF,hG,he⟩ := hw'
  have hC : Integrable C μ := by
    have hda : ContinuousOn (deriv a ∘ u) (tsupport φ) :=
      (ha.continuousOn_deriv_of_isOpen ho (by norm_num)).comp hd.continuous.continuousOn hs
    have hn : Continuous (fun x => ‖mgradient I u x‖ ^ p) :=
      (continuous_norm_mgradient hd).rpow_const (fun _ => Or.inr (zero_lt_one.trans hp).le)
    have hcont : ContinuousOn C (tsupport φ) :=
      (hda.mul hn.continuousOn).mul hφ.continuous.continuousOn
    have hsub : Function.support C ⊆ tsupport φ := by
      intro x hx
      by_contra h
      exact hx (by unfold C; rw [image_eq_zero_of_notMem_tsupport h, mul_zero])
    exact (integrableOn_iff_integrable_of_support_subset hsub).mp
      (hcont.integrableOn_compact hc)
  have hL : (fun x => ‖mgradient I (T ∘ u) x‖ ^ (p - 2) *
      ⟪mgradient I (T ∘ u) x, mgradient I φ x⟫_ℝ) = F - C := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · obtain ⟨b,hb,dT,hba⟩ := hT _ (hs _ hx)
      exact transform_flux hp x (hd.contMDiffAt.mdifferentiableAt (by norm_num))
        (hφ.contMDiffAt.mdifferentiableAt (by norm_num))
        ((ha.contDiffAt (ho.mem_nhds (hs _ hx))).differentiableAt (by norm_num))
        hb dT hba
    · have hz : mgradient I φ x = 0 := mgradient_eq_zero_iff.mpr
        ((notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans mvfderiv_zero)
      have hψ : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        change a (u y) * φ y = 0
        rw [hy, Pi.zero_apply, mul_zero]
      have hz' : mgradient I ψ x = 0 :=
        mgradient_eq_zero_iff.mpr (hψ.mvfderiv_eq.trans mvfderiv_zero)
      simp only [Pi.sub_apply, F, C, hz, hz', inner_zero_right, mul_zero,
        image_eq_zero_of_notMem_tsupport hx, sub_zero]
  have hR : (fun x =>
      (a (u x) * f (u x) - deriv a (u x) * ‖mgradient I u x‖ ^ p) * φ x) = G - C := by
    funext x
    change _ = f (u x) * (a (u x) * φ x) - deriv a (u x) * ‖mgradient I u x‖ ^ p * φ x
    ring
  dsimp only
  rw [hL, hR]
  refine ⟨hF.sub hC, hG.sub hC, ?_⟩
  rw [integral_sub' hF hC, integral_sub' hG hC, he]


end Measure

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open Green Flux Phase
variable [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {m : ℕ} {K : ℝ} {U Y : ℝ → ℝ}

local instance greenBorel : MeasurableSpace M := borel M
local instance greenIsBorel : BorelSpace M := ⟨rfl⟩

variable (I) in
/-- The distributional equation and its sign on the whole open set
of intermediate heights. The final equivalence identifies precisely the
zero set of the source in terms of saturation of the gradient bound. -/
def GreenOn (u : M → ℝ) (U Y f : ℝ → ℝ) (m : ℕ) (p K : ℝ) : Prop :=
    ∃ A : ℝ, (∀ r > 0, Tendsto
      (fun R => ∫ t in r..R, (S K t) ^ (-(m:ℝ) / (p-1))) atTop
      (𝓝 (primitive m p K A r))) ∧
    (∀ x, u x ∈ Ioo 0 (U 0) →
      (0 ≤ Green.source m p K U Y f (u x) (‖mgradient I (radius U ∘ u) x‖ ^ 2) ∧
        (Green.source m p K U Y f (u x) (‖mgradient I (radius U ∘ u) x‖ ^ 2) = 0 ↔
          ‖mgradient I u x‖ = Y (radius U (u x))))) ∧
    ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ → HasCompactSupport φ →
      (∀ x ∈ tsupport φ, u x ∈ Ioo 0 (U 0)) →
      let μ := dV I M
      let g := primitive m p K A ∘ radius U ∘ u
      let L := fun x => ‖mgradient I g x‖ ^ (p-2) * ⟪mgradient I g x, mgradient I φ x⟫_ℝ
      let R := fun x => Green.source m p K U Y f (u x)
        (‖mgradient I (radius U ∘ u) x‖ ^ 2) * φ x
      Integrable L μ ∧ Integrable R μ ∧ (∫ x, L x ∂μ) = ∫ x, R x ∂μ

theorem green_from_distance (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : SmoothWeakOn I (dV I M) univ p u f)
    (hdist : ∀ x y, |radius U (u x) - radius U (u y)| ≤ dist x y) :
    GreenOn I u U Y f m p K := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsLocallyFiniteMeasure (dV I M) := volume_locallyFinite (bundleMetric I M)
  have hw' := extend_dV hw isOpen_univ h.hp hd.contMDiffOn
  obtain ⟨A,hA⟩ := primitive_normalization h.hm h.hp hk
  have du := hd.mdifferentiable (by norm_num)
  refine ⟨A,hA,?_,?_⟩
  · intro x hs
    have hr := (radius_spec h hk hs).1
    have hy := Hyperbolic.speed_pos h hk hr
    have hv : MDifferentiableAt I 𝓘(ℝ) (radius U ∘ u) x :=
      ((radius_derivative h hk hs).differentiableAt.mdifferentiableAt).comp x (du x)
    have hb := Segment.gradient_le_one hv hdist
    have hg := green_radius_norm h hk (du x) hs
    have hp := zero_lt_one.trans h.hp
    have hc := div_pos (h.fpos _ hs.1) (mul_pos (pow_pos (s_pos hk hr) m)
      (Real.rpow_pos_of_pos hy (p-1)))
    refine ⟨(green_nonneg_iff h hk (du x) hs).mpr ((div_le_one hy).mp (hg.symm.trans_le hb)),?_⟩
    unfold Green.source
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
      show (2:ℝ) * (p/2) = p by ring,mul_eq_zero,or_iff_right hc.ne',sub_eq_zero]
    constructor
    · intro h₁
      have he : ‖mgradient I (radius U ∘ u) x‖ = 1 := hb.eq_or_lt.resolve_right (fun hx =>
        (Real.rpow_lt_one (norm_nonneg _) hx hp).ne h₁.symm)
      rw [hg,div_eq_one_iff_eq hy.ne'] at he
      exact he
    intro he
    rw [hg,he,div_self hy.ne',Real.one_rpow]
  intro φ hφ hc hs
  have he : (fun x => Green.source m p K U Y f (u x)
      (‖mgradient I (radius U ∘ u) x‖ ^ 2) * φ x) =
      fun x => (multiplier m p K U Y (u x) * f (u x) -
        deriv (multiplier m p K U Y) (u x) * ‖mgradient I u x‖ ^ p) * φ x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · exact congrArg (· * φ x) (green_density h hk (du x) (hs x hx))
    · simp only [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  dsimp only
  rw [he]
  exact transform_measure (T := primitive m p K A ∘ radius U) hd hw' h.hp hφ hc hs isOpen_Ioo
    (multiplier_smooth h hk) (fun _ ht => transform_derivative h hk A ht)


end PLaplace.VolumeTransfer
end
