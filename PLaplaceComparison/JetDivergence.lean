module

public import PLaplaceComparison.JetOperator
public import PLaplaceComparison.FieldCalculus

@[expose] public section


/-!
# Divergence of the linearized flux on a scalar test function

The flux uses the inverse metric at each point along the coordinate
curve. Its coordinate divergence includes the connection term before
evaluation in the adapted normal frame.
-/

namespace PLaplace.Normal.LocalData
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A component of the first variation of the flux along the i-th axis,
written as the sum of an isotropic term and the rank one correction. -/
noncomputable def testFlux (d : LocalData ι E) (p : ℝ) (ψ : E → ℝ) (i : Option ι) (t : ℝ) :=
  let P := fun (k j : Option ι) (s : ℝ) => part (d.e j) ψ (d.x + s • d.e k)
  d.W (d.x+t • d.e i) ^ (p/2-1) * d.chart.raise P i i t +
    (p-2) * d.W (d.x+t • d.e i) ^ (p/2-2) *
      (d.chart.raise d.chart.v i i t * ∑ j, d.chart.raise d.chart.v i j t * P i j t)

/-- The divergence at the base point. Each derivative is taken along
the same coordinate axis as the corresponding flux component. -/
noncomputable def divLinear (d : LocalData ι E) (p : ℝ) (ψ : E → ℝ) :=
  ∑ i, (deriv (d.testFlux p ψ i) 0 +
    ∑ j, d.Γ i j i d.x * d.testFlux p ψ j 0)

/-- At the base point the covariant divergence is the sum of the
coordinate derivatives, because the Christoffel symbols vanish. -/
theorem lin_eq_div (d : LocalData ι E) (p : ℝ) {ψ : E → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ d.x) :
    d.lin p ψ = d.divLinear p ψ := by
  have hΓ (i j k : Option ι) : d.Γ i j k d.x = 0 := by
    simp [Γ,d.dG]
  unfold divLinear
  simp only [hΓ,zero_mul,Finset.sum_const_zero,add_zero]
  let P := fun (k j : Option ι) (s : ℝ) => part (d.e j) ψ (d.x + s • d.e k)
  let R := fun i j => part (d.e i) (part (d.e j) ψ) d.x
  have hP (i j : Option ι) : P i j 0 = part (d.e j) ψ d.x := by
    simp only [P,zero_smul,add_zero]
  have dP (i j : Option ι) : HasDerivAt (P i j) (R i j) 0 :=
    part_curveAt (part_regularAt (n:=1) hψ (d.e j)) (d.e i)
  unfold lin linearized
  apply Finset.sum_congr rfl
  intro i _
  have hw := (d.chart.w_data i).1
  have hpos : 0 < d.chart.w i 0 := by rw [hw]; exact sq_pos_of_pos d.chart.hc
  obtain ⟨ha,da⟩ := d.chart.raised (dP i) i
  obtain ⟨hb,db⟩ := linearized_product (H := d.chart.H) (R := R) i
    (fun j => (d.chart.velocity i j).1) (fun j => (d.chart.velocity i j).2)
    (hP i) (dP i)
  have h := (fluxD_correct p hpos (d.chart.w_data i).2.1 da db).deriv
  rw [hw,ha,hP,hb] at h
  exact h.symm

end PLaplace.Normal.LocalData
