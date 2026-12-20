module

public import PLaplaceComparison.GlobalWeak
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! # A change of variable in the weak p-Laplacian

On the heights met by the support of a test function, write
`a = (T')^(p-1)` with positive derivative. Testing with `(a ∘ u) * φ`
introduces a single correction term. Its integrability allows the same
term to be subtracted from both sides of the weak identity.
-/

noncomputable section
namespace PLaplace.Intrinsic

open Bundle Set Filter MeasureTheory Topology TauCeti.Manifold
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  {u φ : M → ℝ} {p : ℝ} {f a T : ℝ → ℝ} {O : Set ℝ}

/-- The weighted test is locally Lipschitz in each parametrization.
Only values of the multiplier near the support of φ require regularity. -/
theorem transform_test (hd : ContMDiff I 𝓘(ℝ) 1 u)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hc : HasCompactSupport φ)
    (hs : ∀ x ∈ tsupport φ, u x ∈ O) (ho : IsOpen O) (ha : ContDiffOn ℝ 1 a O) :
    Test I univ ((a ∘ u) * φ) := by
  refine ⟨hc.mul_left, subset_univ _, ?_⟩
  intro g z _ hg
  have htest : ContDiffAt ℝ 1 (((a ∘ u) * φ) ∘ g) z := by
    by_cases hz : g z ∈ tsupport φ
    · have hu' : ContDiffAt ℝ 1 (u ∘ g) z :=
        contMDiffAt_iff_contDiffAt.mp (hd.contMDiffAt.comp z hg)
      have hφ' : ContDiffAt ℝ 1 (φ ∘ g) z :=
        contMDiffAt_iff_contDiffAt.mp (hφ.contMDiffAt.comp z hg)
      have ha' : ContDiffAt ℝ 1 a ((u ∘ g) z) :=
        ha.contDiffAt (ho.mem_nhds (hs _ hz))
      exact (ha'.comp z hu').mul hφ'
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hg.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hz)] with y hy
      change a (u (g y)) * φ (g y) = 0
      change φ (g y) = 0 at hy
      rw [hy, mul_zero]
  exact htest.exists_lipschitzOnWith

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- At critical points the factor `‖∇u‖^(p-2)` is never divided out. -/
theorem transform_flux (hp : 1 < p) (x : M)
    (du : MDifferentiableAt I 𝓘(ℝ) u x) (dφ : MDifferentiableAt I 𝓘(ℝ) φ x)
    (da : DifferentiableAt ℝ a (u x)) {b : ℝ} (hb : 0 < b)
    (dT : HasDerivAt T b (u x)) (hba : b ^ (p - 1) = a (u x)) :
    ‖mgradient I (T ∘ u) x‖ ^ (p - 2) *
        ⟪mgradient I (T ∘ u) x, mgradient I φ x⟫_ℝ =
      ‖mgradient I u x‖ ^ (p - 2) *
        ⟪mgradient I u x, mgradient I ((a ∘ u) * φ) x⟫_ℝ -
        deriv a (u x) * ‖mgradient I u x‖ ^ p * φ x := by
  have hprod : mgradient I ((a ∘ u) * φ) x =
      a (u x) • mgradient I φ x + φ x • mgradient I (a ∘ u) x := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_mgradient, mvfderiv_mul (da.comp_mdifferentiableAt du) dφ]
    simp only [inner_add_left, real_inner_smul_left, inner_mgradient]
    simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  have hscale := flux_smul I p hb u φ x
  rw [mgradient_smul, Pi.smul_apply, hba] at hscale
  have hpow : ‖mgradient I u x‖ ^ (p - 2) * ‖mgradient I u x‖ ^ (2 : ℕ) =
      ‖mgradient I u x‖ ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_add' (norm_nonneg _)
      (show p - 2 + 2 ≠ 0 by linarith), sub_add_cancel]
  rw [mgradient_comp_hasDerivAt dT du, hscale, hprod,
    mgradient_comp_hasDerivAt da.hasDerivAt du, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← hpow]
  ring

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Weak chain rule for an increasing change of variable. Both new
integrands are integrable, including when T is singular at an endpoint
of O outside the heights on the test support. -/
theorem weak_transform (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : Weak I univ p u f)
    (hp : 1 < p) (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hc : HasCompactSupport φ)
    (hs : ∀ x ∈ tsupport φ, u x ∈ O) (ho : IsOpen O) (ha : ContDiffOn ℝ 1 a O)
    (hT : ∀ s ∈ O, ∃ b > 0, HasDerivAt T b s ∧ b ^ (p - 1) = a s) :
    let μ := TauCeti.riemannianVolume I M
    let L := fun x => ‖mgradient I (T ∘ u) x‖ ^ (p - 2) *
      ⟪mgradient I (T ∘ u) x, mgradient I φ x⟫_ℝ
    let R := fun x => (a (u x) * f (u x) - deriv a (u x) * ‖mgradient I u x‖ ^ p) * φ x
    Integrable L μ ∧ Integrable R μ ∧ (∫ x, L x ∂μ) = ∫ x, R x ∂μ := by
  let μ := TauCeti.riemannianVolume I M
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

end PLaplace.Intrinsic
end
