module

public import PLaplaceComparison.JetOperator
public import PLaplaceComparison.FieldCalculus
public import PLaplaceComparison.InverseAlgebra

@[expose] public section


/-!
# A composition law for the linearized operator

The gradient points along the distinguished axis. The second derivative
of the scalar function contributes in this direction alone. The first
derivative multiplies the p-Laplacian of V.
-/

namespace PLaplace.Normal.LocalData
open scoped Classical
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lin_comp (d : LocalData ι E) (p : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ (d.V d.x)) :
    d.lin p (ψ ∘ d.V) =
      (p-1)*(deriv (deriv ψ) (d.V d.x)*(d.W d.x)^(p/2) +
        deriv ψ (d.V d.x)*d.pLaplacian p 0) := by
  let a := deriv ψ (d.V d.x)
  let b := deriv (deriv ψ) (d.V d.x)
  have h₁ (i : Option ι) : part (d.e i) (ψ ∘ d.V) d.x =
      a * (if i = none then d.c else 0) := by
    rw [part_comp (d.smooth_V.of_le (by norm_num)) (hψ.of_le (by norm_num)),d.dv]
  have h₂ (i : Option ι) : part (d.e i) (part (d.e i) (ψ ∘ d.V)) d.x =
      (if i = none then b * d.c ^ 2 else 0) + a * d.chart.H i i := by
    rw [part_comp_two d.smooth_V hψ,d.dv]
    change b * (if i = none then d.c else 0) * (if i = none then d.c else 0) +
      a * d.chart.H i i = _
    cases i <;> simp
    ring
  have htr : (∑ i, part (d.e i) (part (d.e i) (ψ ∘ d.V)) d.x) =
      b * d.c ^ 2 + a * Bochner.tr d.chart.H := by
    simp only [h₂,Finset.sum_add_distrib, ← Finset.mul_sum,Bochner.tr]
    simp
  have hrow : (∑ j, d.chart.H none j * part (d.e j) (ψ ∘ d.V) d.x) =
      d.chart.H none none * (a * d.c) := by
    simp [h₁]
  have hw : (d.W d.x) ^ (p/2) = (d.W d.x) ^ (p/2-1) * d.W d.x := by
    rw [← Real.rpow_add_one d.w_pos.ne',sub_add_cancel]
  rw [lin,linearized_sum p d.c d.hc,htr,hrow,h₂ none,h₁ none,
    d.axis_op,hw,d.W_value]
  simp only [ite_true]
  have hc := d.hc
  unfold a b
  field_simp
  ring

end PLaplace.Normal.LocalData
