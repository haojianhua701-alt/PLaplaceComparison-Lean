module

public import PLaplaceApplications

@[expose] public section

/-!
# Ricci curvature in the adapted coordinates

Compute the connection from the metric and its inverse throughout the
chart. At the base point both the product terms in the curvature and
the derivatives falling on the prefactor of the connection disappear.
-/

noncomputable section
namespace PLaplace.Normal.LocalData

open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (d : LocalData ι E)

/-- The Levi-Civita coefficient Γᵏᵢⱼ, with the upper index last. -/
def christoffel (i j k : Option ι) (y : E) : ℝ :=
  ∑ l, d.g k l y * (part (d.e i) (d.G j l) y + part (d.e j) (d.G i l) y -
    part (d.e l) (d.G i j) y) / 2

/-- The coordinate expression for the Ricci contraction. -/
def coordinateRicci (i j : Option ι) (y : E) : ℝ :=
  ∑ k, (part (d.e k) (d.christoffel i j k) y -
    part (d.e i) (d.christoffel k j k) y +
    ∑ l, (d.christoffel i j l y * d.christoffel k l k y -
      d.christoffel k j l y * d.christoffel i l k y))

theorem christoffel_zero (i j k : Option ι) : d.christoffel i j k d.x = 0 := by
  simp [christoffel, d.dG]

theorem christoffel_regular (i j k : Option ι) :
    ContDiffAt ℝ 1 (d.christoffel i j k) d.x := by
  unfold christoffel
  apply ContDiffAt.sum
  intro l _
  have h (a b c : Option ι) : ContDiffAt ℝ 1 (part (d.e a) (d.G b c)) d.x :=
    part_regularAt (n := 1) (d.hG b c) (d.e a)
  exact (((d.hg k l).of_le (by norm_num)).mul
    (((h i j l).add (h j i l)).sub (h l i j))).div_const 2

/-- The coordinate derivative of the connection at the center, expressed
in terms of the second derivatives of the inverse metric. -/
theorem part_christoffel (a i j k : Option ι) :
    part (d.e a) (d.christoffel i j k) d.x = gammaD d.chart.B a i j k := by
  have h (b u v : Option ι) :
      HasDerivAt (fun t : ℝ => part (d.e b) (d.G u v) (d.x + t • d.e a))
        (-d.chart.B a b u v) 0 := by
    have hd := part_curveAt (part_regularAt (n := 1) (d.hG u v) (d.e b)) (d.e a)
    rw [inverse_part d.hG d.hg d.inv d.hG0 d.hg0 (d.e a) (d.e b)
      (d.dG a) (d.dG b) u v] at hd
    exact hd
  have hs : HasDerivAt (fun t : ℝ => d.christoffel i j k (d.x + t • d.e a))
      (∑ l, d.g k l d.x * gammaD d.chart.B a i j l) 0 := by
    unfold christoffel
    apply HasDerivAt.fun_sum
    intro l _
    have hg := part_curveAt ((d.hg k l).of_le (by norm_num)) (d.e a)
    have hd := (hg.mul (((h i j l).add (h j i l)).sub (h l i j))).div_const 2
    simp only [d.dg, zero_mul, zero_add, zero_smul, add_zero] at hd
    rw [sub_neg_eq_add] at hd
    rw [gammaD, ← mul_div_assoc, sub_eq_add_neg]
    exact hd
  have he := (part_curveAt (d.christoffel_regular i j k) (d.e a)).unique hs
  simpa [d.hg0] using he

/-- The curvature term of the normal-coordinate Bochner identity agrees
with the Ricci tensor calculated directly from the metric. -/
theorem coordinateRicci_eq_ric00 :
    d.coordinateRicci none none d.x = ric00 d.chart.B := by
  simp [coordinateRicci, ric00, d.part_christoffel, d.christoffel_zero]

end PLaplace.Normal.LocalData
