module

public import PLaplaceComparison.Bochner
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


/-!
# The Hessian energy in a frame adapted to the gradient

The index none denotes the gradient direction. The indices some i
are tangent to the level set. Symmetry equates the contributions
from the two off-diagonal blocks.
-/

namespace PLaplace.Normal

variable {ι : Type*} [Fintype ι]

noncomputable def rowSq (H : Option ι → Option ι → ℝ) : ℝ :=
  ∑ i, H none i ^ 2

noncomputable def weightedEnergy (p : ℝ) (H : Option ι → Option ι → ℝ) : ℝ :=
  ∑ i : Option ι, ∑ j : Option ι,
    (if i.isNone then p-1 else 1) * (if j.isNone then p-1 else 1) * H i j ^ 2

theorem frame_energy (p l : ℝ) (H : Option ι → Option ι → ℝ)
    (hs : ∀ i j, H i j = H j i) :
    Bochner.energy H + (p-2) * rowSq H + 2*(l-1)*(rowSq H+(p-2)*H none none ^ 2) =
      (p-1)*(2*l-1)*H none none ^ 2 + (2*l+p-2)*(∑ i : ι, H none (some i) ^ 2) +
        Bochner.energy (fun i j : ι => H (some i) (some j)) := by
  have hsym (i : ι) : H (some i) none = H none (some i) := hs _ _
  simp only [Bochner.energy, rowSq, Fintype.sum_option, hsym, Finset.sum_add_distrib]
  ring

theorem weighted_energy (p : ℝ) (H : Option ι → Option ι → ℝ)
    (hs : ∀ i j, H i j = H j i) :
    Bochner.energy H + (p-2)*rowSq H + 2*(p/2-1)*(rowSq H+(p-2)*H none none ^ 2) =
      weightedEnergy p H := by
  rw [frame_energy p (p/2) H hs]
  have hsym (i : ι) : H (some i) none = H none (some i) := hs _ _
  simp [weightedEnergy, Bochner.energy, Fintype.sum_option, hsym,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end PLaplace.Normal
