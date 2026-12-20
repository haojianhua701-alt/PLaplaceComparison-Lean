module

public import PLaplaceApplications
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# A local inverse metric

Symmetrizing the matrix preserves its germ. Its determinant is one at
the centre, so the cofactor quotient gives a symmetric representative
of the inverse on a neighbourhood.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Normal
open Filter
open scoped Topology Matrix

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_product {x : E} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) x) :
    ContDiffAt ℝ 2 (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact contDiffAt_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

variable [Fintype ι] [DecidableEq ι]

private theorem smooth_det {x : E} {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun y => A y i j) x) :
    ContDiffAt ℝ 2 (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (smooth_product Finset.univ (fun i y => A y (σ i) i)
    (fun i => hA (σ i) i))

private theorem smooth_adjugate {x : E} {A : E → Matrix ι ι ℝ}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun y => A y i j) x) (i j : ι) :
    ContDiffAt ℝ 2 (fun y => (A y).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  apply smooth_det (A := fun y => (A y).updateRow j (Pi.single i 1))
  intro k l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hk]
    exact hA k l

/-- A symmetric metric equal to the identity at a point and of class
`C²` there has a symmetric `C²` inverse near that point. -/
theorem inverse_metric (x : E) (G : Option ι → Option ι → E → ℝ)
    (h0 : ∀ i j, G i j x = if i = j then 1 else 0)
    (hG : ∀ i j, ContDiffAt ℝ 2 (G i j) x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, G i j y = G j i y) :
    ∃ g : Option ι → Option ι → E → ℝ,
      (∀ i j, ContDiffAt ℝ 2 (g i j) x) ∧ (∀ i j, g i j = g j i) ∧
      (∀ᶠ y in 𝓝 x, ∀ i j, (∑ k, G i k y * g k j y) = if i = j then 1 else 0) := by
  let A : E → Matrix (Option ι) (Option ι) ℝ := fun y =>
    Matrix.of fun i j => (G i j y + G j i y) / 2
  have hA (i j : Option ι) : ContDiffAt ℝ 2 (fun y => A y i j) x :=
    ((hG i j).add (hG j i)).div_const 2
  have hsym (y : E) : (A y)ᵀ = A y := by
    ext i j
    simp only [Matrix.transpose_apply, A, Matrix.of_apply, add_comm]
  have heq : ∀ᶠ y in 𝓝 x, ∀ i j, A y i j = G i j y := by
    filter_upwards [hs] with y hy
    intro i j
    change (G i j y + G j i y) / 2 = _
    rw [hy j i]
    ring
  have hAx : A x = 1 := by
    ext i j
    rw [heq.self_of_nhds i j, h0, Matrix.one_apply]
  have hd : (A x).det ≠ 0 := by rw [hAx, Matrix.det_one]; exact one_ne_zero
  have hdet := smooth_det (A := A) hA
  refine ⟨fun i j y => (A y).adjugate i j / (A y).det, ?_, ?_, ?_⟩
  · intro i j
    exact (smooth_adjugate (A := A) hA i j).div hdet hd
  · intro i j
    funext y
    have h := Matrix.adjugate_transpose (A y)
    rw [hsym y] at h
    exact congrArg (fun B : Matrix (Option ι) (Option ι) ℝ => B j i / (A y).det) h
  · filter_upwards [heq, hdet.continuousAt.eventually_ne hd] with y hy hdy
    intro i j
    simp only [← hy, ← mul_div_assoc]
    rw [← Finset.sum_div, ← Matrix.mul_apply, Matrix.mul_adjugate,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    exact mul_div_cancel_left₀ _ hdy

end PLaplace.Normal
end
