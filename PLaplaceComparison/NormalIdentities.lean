module

public import PLaplaceComparison.NormalBochner

@[expose] public section


/-!
# The three formulas of Lemma 2.1 in normal coordinates

All quantities are evaluated on the Taylor coefficients at one point.
The only identities on the arrays are symmetry of ordinary partials
and symmetry of the metric.
-/

namespace PLaplace.Normal
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem lemma_2_1_coordinates (p c : ℝ) (H : Option ι → Option ι → ℝ)
    (T : Option ι → Option ι → Option ι → ℝ)
    (B : Option ι → Option ι → Option ι → Option ι → ℝ)
    (hp : 1 < p) (hc : 0 < c)
    (hH : ∀ i j, H i j = H j i)
    (ht : ∀ i, T i i none = T none i i)
    (hB : ∀ a b i j, B a b i j = B b a i j)
    (hs : ∀ a b i j, B a b i j = B a b j i) :
    L p 1 c H T B / 2 =
      (c^2)^(p/2-1)*(Bochner.energy H+c^2*ric00 B) +
      (p-2)/4*(c^2)^(p/2-2)*(∑ i, (2*c*H none i)^2) + pairing p c H T B ∧
    L p (p/2) c H T B / p =
      (c^2)^(p-2)*(weightedEnergy p H+c^2*ric00 B) +
      (c^2)^(p/2-1)*pairing p c H T B ∧
    ∀ l : ℝ, 0 < l → L p l c H T B / (2*l*(c^2)^(l+p/2-2)) =
      (p-1)*(2*l-1)*H none none^2 + (2*l+p-2)*(∑ i : ι, H none (some i)^2) +
      Bochner.energy (fun i j : ι => H (some i) (some j)) + c^2*ric00 B +
      (c^2)^(1-p/2)*pairing p c H T B := by
  have hc2 := sq_pos_of_pos hc
  have h := fun l => power_bochner p l c H T B hc ht hB hs
  refine ⟨?_,?_,?_⟩
  · rw [h 1, sub_self, Real.rpow_zero,
      show p/2-2 = p/2-1-1 by ring, Real.rpow_sub_one hc2.ne' (p/2-1)]
    simp only [mul_pow, ← Finset.mul_sum, rowSq]
    field_simp
    ring
  · have hp' : 0 < p := by linarith
    rw [h (p/2), weighted_energy p H hH,
      show p-2 = (p/2-1)+(p/2-1) by ring, Real.rpow_add hc2]
    field_simp
  intro l hl
  rw [h l, frame_energy p l H hH,
    show l+p/2-2 = (l-1)+(p/2-1) by ring, Real.rpow_add hc2,
    show 1-p/2 = -(p/2-1) by ring, Real.rpow_neg hc2.le]
  have ha := Real.rpow_pos_of_pos hc2 (l-1)
  have hb := Real.rpow_pos_of_pos hc2 (p/2-1)
  field_simp

end
end PLaplace.Normal
