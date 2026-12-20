module

public import Selection
public import ExcessTest

/-!
# The weak equation at the selected scale

We keep the original tangent-space inner products and express both
gradients in units of the dilated length. A constant volume factor
would multiply both sides of the weak equation by the same number.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Selection
open Bundle Set Metric MeasureTheory TauCeti.Manifold Intrinsic Existence VolumeTransfer
open scoped Manifold ContDiff InnerProductSpace

private theorem flux_dilate {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : ℝ) {μ : ℝ} (hμ : 0 < μ) (v w : F) :
    ‖μ⁻¹ • v‖ ^ (p-2) * ⟪μ⁻¹ • v, μ⁻¹ • w⟫_ℝ =
      (μ^p)⁻¹ * (‖v‖ ^ (p-2) * ⟪v, w⟫_ℝ) := by
  have h := inv_pos.mpr hμ
  have he : (μ^p)⁻¹ = (μ⁻¹) ^ (p-2) * μ⁻¹ * μ⁻¹ := by
    rw [← Real.inv_rpow hμ.le, ← Real.rpow_add_one h.ne', ← Real.rpow_add_one h.ne',
      show p-2+1+1 = p by ring]
  rw [norm_smul,Real.norm_of_nonneg h.le,Real.mul_rpow h.le (norm_nonneg _),
    real_inner_smul_left,real_inner_smul_right,he]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] {ν : Measure M} {Ω : Set M}
  {u : M → ℝ} {f : ℝ → ℝ} {p b r γ T l : ℝ} {x y : M}

/-- Weak equation after dividing the solution by its reference height,
still in the original length units. -/
theorem weak_height (hw : WeakOn I ν Ω p u f)
    (hp : 1 < p) (hf : ∀ s > 0, 0 < f s) (hb : 0 < b) :
    WeakOn I ν Ω p (b⁻¹ • u) (fun s => factor f p b ^ p * normalized f b s) := by
  have hsrc (z : M) :
      factor f p b ^ p * normalized f b ((b⁻¹ • u) z) = (b⁻¹) ^ (p-1) * f (u z) := by
    rw [factor_pow hp hb hf, Scale.H, normalized, Pi.smul_apply,smul_eq_mul,
      mul_inv_cancel_left₀ hb.ne', Real.inv_rpow hb.le]
    have hpw := Real.rpow_pos_of_pos hb (p-1)
    have hfb := hf b hb
    field_simp
  intro φ hφ
  obtain ⟨hF,hG,he⟩ := hw φ hφ
  dsimp only
  simp only [flux_smul I p (inv_pos.mpr hb),hsrc,mul_assoc]
  refine ⟨hF.const_mul _,hG.const_mul _,?_⟩
  rw [integral_const_mul, integral_const_mul, he]

/-- The rescaled test identity, including finiteness of both integrals.
The vector μ⁻¹ ∇v gives the components of the new gradient in the
rescaled orthonormal frame. -/
theorem weak_scaled (hw : WeakOn I ν Ω p u f)
    (hp : 1 < p) (hf : ∀ s > 0, 0 < f s) (hb : 0 < b)
    (φ : M → ℝ) (hφ : Test I Ω φ) :
    let μ := factor f p b
    let U := b⁻¹ • u
    let F := fun z => ‖μ⁻¹ • mgradient I U z‖ ^ (p-2) *
      ⟪μ⁻¹ • mgradient I U z, μ⁻¹ • mgradient I φ z⟫_ℝ
    let G := fun z => normalized f b (U z) * φ z
    IntegrableOn F Ω ν ∧ IntegrableOn G Ω ν ∧
      (∫ z in Ω, F z ∂ν) = ∫ z in Ω, G z ∂ν := by
  let μ := factor f p b
  let U := b⁻¹ • u
  have hμ : 0 < μ := factor_pos hb hf
  have hpw := Real.rpow_pos_of_pos hμ p
  obtain ⟨hF,hG,he⟩ := weak_height hw hp hf hb φ hφ
  have hs (z : M) : (μ^p)⁻¹ * (μ^p * normalized f b (U z) * φ z) =
      normalized f b (U z) * φ z := by
    rw [mul_assoc (μ^p),inv_mul_cancel_left₀ hpw.ne']
  have hi := hG.const_mul ((μ^p)⁻¹)
  have he' := congrArg (fun t => (μ^p)⁻¹ * t) he
  dsimp only at he' ⊢
  rw [← integral_const_mul, ← integral_const_mul] at he'
  simp only [μ,U] at hs
  simp only [μ,hs] at hi he'
  simp only [flux_dilate p (factor_pos (p := p) hb hf)]
  exact ⟨hF.const_mul _,hi,he'⟩

/-- The genuinely selected ball lies in the equation's domain, carries
the normalized equation and has the normalized height bound. -/
theorem Pick.weak_normalized (h : Pick u γ r y x l)
    (hw : WeakOn I ν Ω p u f) (hs : ball y r ⊆ Ω)
    (hp : 1 < p) (hf : ∀ s > 0, 0 < f s) (hγ : 0 < γ)
    (hT : 1 < T) (he : T^2 = l * factor f p (u x)) :
    let b := u x
    let μ := factor f p b
    let U := b⁻¹ • u
    let A := {z : M | μ * dist z x < T}
    A ⊆ Ω ∧ U x = 1 ∧ (∀ z ∈ A, U z ≤ (1-T⁻¹) ^ (-(2*γ))) ∧
      WeakOn I ν A p U (fun s => μ^p * normalized f b s) ∧
      ∀ φ : M → ℝ, Test I A φ →
        let F := fun z => ‖μ⁻¹ • mgradient I U z‖ ^ (p-2) *
          ⟪μ⁻¹ • mgradient I U z, μ⁻¹ • mgradient I φ z⟫_ℝ
        let G := fun z => normalized f b (U z) * φ z
        IntegrableOn F A ν ∧ IntegrableOn G A ν ∧
          (∫ z in A, F z ∂ν) = ∫ z in A, G z ∂ν := by
  let μ := factor f p (u x)
  let A := {z : M | μ * dist z x < T}
  have hu (z : M) (hz : z ∈ A) :=
    h.normalized_ball hγ (factor_pos h.val hf) hT he z (le_of_lt hz)
  have hA : A ⊆ Ω := fun z hz => hs (hu z hz).1
  have hw' := hw.mono hA
  refine ⟨hA, inv_mul_cancel₀ h.val.ne', ?_, weak_height hw' hp hf h.val,
    weak_scaled hw' hp hf h.val⟩
  intro z hz
  change (u x)⁻¹ * u z ≤ _
  rw [← div_eq_inv_mul]
  exact (hu z hz).2

end PLaplace.Selection
