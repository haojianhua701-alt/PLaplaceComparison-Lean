module

public import PLaplaceComparison.NormalFrame
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section


/-!
# Linearizing the p-Laplace flux at a regular point

At the vector g perturb every component in the direction z, differentiate
the squared norm, and use the real power rule at its positive value. In
the adapted frame the resulting derivative has eigenvalue p-1 times
the tangential eigenvalue in the gradient direction.
-/

namespace PLaplace.Normal

variable {ι : Type*} [Fintype ι]

private theorem affine_derivative (a b : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a

theorem squared_norm_derivative (g z : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ j, (g j + t * z j)^2)
      (2 * (∑ j, g j * z j)) 0 := by
  have h (j : ι) :
      HasDerivAt (fun t : ℝ => (g j + t * z j)^2) (2 * (g j * z j)) 0 := by
    convert (affine_derivative (g j) (z j)).pow 2 using 1
    norm_num
    ring
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun j t => (g j + t * z j)^2)
    (A' := fun j => 2 * (g j * z j)) (fun j _ => h j)

theorem flux_linearization (p : ℝ) (g z : ι → ℝ) (hw : 0 < ∑ j, g j ^ 2) (i : ι) :
    HasDerivAt (fun t : ℝ => (∑ j, (g j + t * z j)^2)^(p/2-1) * (g i + t * z i))
      ((∑ j, g j ^ 2)^(p/2-1) *
        (z i + (p-2) * (∑ j, g j * z j) / (∑ j, g j ^ 2) * g i)) 0 := by
  have hw0 : (∑ j, (g j + 0 * z j)^2) ≠ 0 := by simpa using hw.ne'
  have hd := ((squared_norm_derivative g z).rpow_const (p := p/2-1) (Or.inl hw0)).mul
    (affine_derivative (g i) (z i))
  simp only [zero_mul,add_zero,Real.rpow_sub_one hw.ne' (p/2-1)] at hd
  convert hd using 1
  ring

theorem adapted_linearization (p : ℝ) (g z : Option ι → ℝ) {c : ℝ}
    (hc : 0 < c) (h0 : g none = c) (ht : ∀ j, g (some j) = 0) (i : Option ι) :
    HasDerivAt (fun t : ℝ => (∑ j, (g j + t * z j)^2)^(p/2-1) * (g i + t * z i))
      (c^(p-2) * ((if i.isNone then p-1 else 1) * z i)) 0 := by
  have hw : (∑ j, g j ^ 2) = c^2 := by simp [Fintype.sum_option,h0,ht]
  have hd : (∑ j, g j * z j) = c * z none := by simp [Fintype.sum_option,h0,ht]
  have he : (c^2)^(p/2-1) = c^(p-2) := by
    rw [← Real.rpow_natCast_mul hc.le]
    norm_num
    ring_nf
  have hi := flux_linearization p g z (by rw [hw]; exact sq_pos_of_pos hc) i
  rw [hw,hd,he] at hi
  convert hi using 1
  apply congrArg (fun v : ℝ => c^(p-2) * v)
  cases i with
  | none =>
    simp [h0]
    field_simp
    ring
  | some j => simp [ht]

end PLaplace.Normal
