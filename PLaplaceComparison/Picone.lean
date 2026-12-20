module

public import PLaplaceComparison.PiconeYoung
public import PLaplaceComparison.PiconeTest
public import PLaplaceComparison.PiconeEnergy
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section


/-! # The integral estimate of Lemma 2.5 on a coordinate domain

The space of coordinates is a real finite dimensional normed space.
The continuous field A maps the differential to the components of the
gradient in a moving orthonormal frame. The measure may have a density.
We use the weak formulation with compactly supported locally Lipschitz
tests. Admissibility of the particular Picone test and its almost
everywhere differential are proved below. Equivalence to a formulation
using only smooth tests on an arbitrary manifold is a separate issue.
-/

namespace PLaplace.Picone
open Filter MeasureTheory Measure
open scoped NNReal InnerProductSpace
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Weak (μ : Measure E) (A : E → (E →L[ℝ] ℝ) →L[ℝ] F)
    (p : ℝ) (u : E → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ φ : E → ℝ, LocallyLipschitz φ → HasCompactSupport φ →
    Integrable (fun x => ‖grad A u x‖ ^ (p-2) * ⟪grad A u x, grad A φ x⟫_ℝ) μ ∧
    Integrable (fun x => f (u x) * φ x) μ ∧
    (∫ x, ‖grad A u x‖ ^ (p-2) * ⟪grad A u x, grad A φ x⟫_ℝ ∂μ) =
      ∫ x, f (u x) * φ x ∂μ

variable [FiniteDimensional ℝ E]
  {μ ν : Measure E} [IsLocallyFiniteMeasure μ] [ν.IsAddHaarMeasure]
  {A : E → (E →L[ℝ] ℝ) →L[ℝ] F} {p : ℝ} {u η : E → ℝ} {f : ℝ → ℝ} {L : ℝ≥0}

theorem weak_lemma_2_5 (hμ : μ ≪ ν) (hA : Continuous A)
    (hp : 1 < p) (hu : ∀ x, 0 < u x) (hu' : ContDiff ℝ 1 u)
    (hw : Weak μ A p u f) (hη : LipschitzWith L η) (ht : ∀ x, 0 ≤ η x)
    (hc : HasCompactSupport η) :
    (∫ x, f (u x) / u x ^ (p-1) * η x ^ p ∂μ) ≤
      ∫ x, ‖grad A η x‖ ^ p ∂μ := by
  obtain ⟨hl, _, he⟩ := hw (test p u η) (test_local hp hu hu' hη) (test_compact hp hc)
  have eq : (fun x => f (u x) / u x ^ (p-1) * η x ^ p) =
      fun x => f (u x) * test p u η x := by
    funext x
    unfold test
    rw [show 1-p = -(p-1) by ring, Real.rpow_neg (hu x).le, div_eq_mul_inv]
    ring
  rw [eq, ← he]
  have hi : Integrable (fun x => ‖grad A η x‖ ^ p) μ :=
    energy_integrable μ A hA hη hc hp
  have hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ η x :=
    hμ.ae_le (hη.ae_differentiableAt (μ:=ν))
  apply integral_mono_ae hl hi
  filter_upwards [hd] with x hx
  rw [grad_test A hp (hu x) (hu'.differentiable (by norm_num) x) hx]
  exact picone_bound p (u x) (η x) hp (hu x) (ht x) (grad A u x) (grad A η x)

end
end PLaplace.Picone
