module

public import PLaplaceComparison.RegularPoint

@[expose] public section


/-!
# The pointwise linearized operator on scalar test functions

The two arrays entering the normal-frame expression are evaluated by
differentiating the test function. For powers of W the expression agrees
with the divergence of the linearized flux computed in RegularPoint.
-/

namespace PLaplace.Normal.LocalData
open Filter Topology
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficients are fixed by d. Only the test function varies. -/
noncomputable def lin (d : LocalData ι E) (p : ℝ) (ψ : E → ℝ) :=
  linearized p d.c d.chart.H (fun i => part (d.e i) ψ d.x)
    (fun i => part (d.e i) (part (d.e i) ψ) d.x)

theorem lin_W (d : LocalData ι E) (p l : ℝ) :
    d.lin p (fun y => d.W y ^ l) = d.Lp p l := by
  have h₁ (i : Option ι) : part (d.e i) (fun y => d.W y ^ l) d.x =
      Z l d.chart.c d.chart.H i :=
    (curve_twice (d.power_reg l) (d.e i)).2.1.unique (d.chart.power_data l i).1
  have h₂ (i : Option ι) : part (d.e i) (part (d.e i) (fun y => d.W y ^ l)) d.x =
      X l d.chart.c d.chart.H d.chart.T d.chart.B i :=
    (curve_twice (d.power_reg l) (d.e i)).2.2.unique (d.chart.power_data l i).2
  rw [d.Lp_eq, d.chart.operator_eq, L, lin]
  simp only [h₁,h₂]
  rfl

/-- Compute both derivatives along one axis. The first derivative
identity holds on a neighborhood, so it can be differentiated at zero. -/
theorem part_sub_div (a x : E) (r s : ℝ) {u v : E → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    part a (fun y => u y / r - v y / s) x = part a u x / r - part a v x / s ∧
    part a (part a (fun y => u y / r - v y / s)) x =
      part a (part a u) x / r - part a (part a v) x / s := by
  obtain ⟨hu₀,hu₁,hu₂⟩ := curve_twice hu a
  obtain ⟨hv₀,hv₁,hv₂⟩ := curve_twice hv a
  have hd := (curve_twice ((hu.div_const r).sub (hv.div_const s)) a).2
  refine ⟨hd.1.unique ((hu₁.div_const r).sub (hv₁.div_const s)),hd.2.unique ?_⟩
  apply ((hu₂.div_const r).sub (hv₂.div_const s)).congr_of_eventuallyEq
  filter_upwards [hu₀,hv₀] with t hut hvt
  exact ((hut.hasDerivAt.div_const r).sub (hvt.hasDerivAt.div_const s)).deriv

theorem lin_sub_div (d : LocalData ι E) (p r s : ℝ) {u v : E → ℝ}
    (hu : ContDiffAt ℝ 2 u d.x) (hv : ContDiffAt ℝ 2 v d.x) :
    d.lin p (fun y => u y / r - v y / s) = d.lin p u / r - d.lin p v / s := by
  have h₁ (i : Option ι) := (part_sub_div (d.e i) d.x r s hu hv).1
  have h₂ (i : Option ι) := (part_sub_div (d.e i) d.x r s hu hv).2
  unfold lin
  simp only [h₂,h₁,linearized_sum p d.c d.hc]
  simp only [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div]
  ring

end PLaplace.Normal.LocalData
