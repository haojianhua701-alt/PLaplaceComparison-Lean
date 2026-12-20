module

public import PLaplaceComparison.NormalRicci
public import PLaplaceComparison.NormalFrame

@[expose] public section


/-!
# Trace of the second derivative of the squared gradient

At the base point the gradient is c in the distinguished direction.
T contains ordinary third derivatives and B the second derivatives
of the inverse metric in these coordinates.
-/

namespace PLaplace.Normal
noncomputable section
variable {ι : Type*} [Fintype ι]

noncomputable def w2 (c : ℝ) (H : Option ι → Option ι → ℝ)
    (T : Option ι → Option ι → Option ι → ℝ)
    (B : Option ι → Option ι → Option ι → Option ι → ℝ) (i : Option ι) : ℝ :=
  2*(∑ j, H i j ^ 2) + 2*c*T i i none + c^2*B i i none none

noncomputable def lapD (c : ℝ) (T : Option ι → Option ι → Option ι → ℝ)
    (B : Option ι → Option ι → Option ι → Option ι → ℝ) : ℝ :=
  (∑ i, T none i i) - c*(∑ i, gammaD B none i i none)

theorem trace_w2 (c : ℝ) (H : Option ι → Option ι → ℝ)
    (T : Option ι → Option ι → Option ι → ℝ)
    (B : Option ι → Option ι → Option ι → Option ι → ℝ)
    (ht : ∀ i, T i i none = T none i i)
    (hB : ∀ a b i j, B a b i j = B b a i j)
    (hs : ∀ a b i j, B a b i j = B a b j i) :
    (∑ i, w2 c H T B i)/2 = Bochner.energy H + c*lapD c T B + c^2*ric00 B := by
  calc
    _ = Bochner.energy H + c*(∑ i, T none i i) + c^2*((∑ i, B i i none none)/2) := by
      simp only [w2, ht, Bochner.energy, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = _ := by
      rw [ricci_trace B hB hs, driftD_eq, lapD]
      ring

end
end PLaplace.Normal
