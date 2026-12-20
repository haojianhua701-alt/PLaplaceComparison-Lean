module

public import PLaplaceComparison.NormalFlux
public import PLaplaceComparison.NormalFrame

@[expose] public section


/-!
# Directional derivatives of the gradient pairings

V and P are curves of coordinate components along a fixed coordinate line.
The index none is the direction of the gradient of v at the origin.
Only the values and first derivatives of these component curves enter here.
-/

namespace PLaplace.Normal

variable {ι : Type*} [Fintype ι]
  {V W P : Option ι → ℝ → ℝ} {H R : Option ι → Option ι → ℝ}
  {D Z A : Option ι → ℝ} {c : ℝ}

theorem pair_derivative
    (hV : ∀ j, V j 0 = along j c)
    (dV : ∀ j, HasDerivAt (V j) (D j) 0)
    (hP : ∀ j, P j 0 = Z j)
    (dP : ∀ j, HasDerivAt (P j) (A j) 0) :
    (∑ j, V j 0 * P j 0) = c*Z none ∧
    HasDerivAt (fun t => ∑ j, V j t * P j t)
      ((∑ j, D j * Z j) + c*A none) 0 := by
  have hv (X : Option ι → ℝ) : (∑ j, V j 0 * X j) = c * X none := by
    simp [Fintype.sum_option,hV,along]
  constructor
  · simp_rw [hP]
    exact hv Z
  have hd : HasDerivAt (fun t => ∑ j, V j t * P j t)
      (∑ j, (D j * P j 0 + V j 0 * A j)) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (dV j).mul (dP j)
  rw [Finset.sum_add_distrib,hv A] at hd
  simpa only [hP] using hd

/-- Evaluate the inner product of the gradients of v and w, divided by two,
and differentiate along the distinguished axis. -/
theorem gradient_pair
    (hV : ∀ j, V j 0 = along j c)
    (dV : ∀ j, HasDerivAt (V j) (H none j) 0)
    (hW : ∀ j, W j 0 = 2*c*H none j)
    (dW : ∀ j, HasDerivAt (W j) (A j) 0) :
    (∑ j, V j 0 * W j 0) / 2 = c^2 * H none none ∧
    HasDerivAt (fun t => (∑ j, V j t * W j t) / 2)
      (c * rowSq H + c*A none / 2) 0 := by
  obtain ⟨hv,hd⟩ := pair_derivative (D := H none)
    (Z := fun j => 2*c*H none j) hV dV hW dW
  constructor
  · rw [hv]
    ring
  have he (j : Option ι) : H none j * (2*c*H none j) = (2*c) * H none j^2 := by ring
  convert hd.div_const 2 using 1
  simp_rw [he]
  rw [← Finset.mul_sum,rowSq]
  ring

/-- Differentiate the product appearing in the rank-one part of the
linearized flux, along the i-th axis. The last factor is the gradient
pairing with the test function. -/
theorem linearized_product (i : Option ι)
    (hV : ∀ j, V j 0 = along j c)
    (dV : ∀ j, HasDerivAt (V j) (H i j) 0)
    (hP : ∀ j, P j 0 = Z j)
    (dP : ∀ j, HasDerivAt (P j) (R i j) 0) :
    V i 0 * (∑ j, V j 0 * P j 0) = along i (c^2 * Z none) ∧
    HasDerivAt (fun t => V i t * ∑ j, V j t * P j t)
      (H i i * (c*Z none) +
        along i (c*((∑ j, H none j * Z j) + c*R none none))) 0 := by
  obtain ⟨hv,hd⟩ := pair_derivative (D := H i) (A := R i) hV dV hP dP
  constructor
  · rw [hv,hV]
    cases i <;> simp [along]
    ring
  apply ((dV i).mul hd).congr_deriv
  rw [hv,hV]
  cases i <;> simp [along]

end PLaplace.Normal
