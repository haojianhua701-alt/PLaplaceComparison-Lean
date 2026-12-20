module

public import PLaplaceComparison.NormalTrace
public import PLaplaceComparison.NormalGradient
public import PLaplaceComparison.NormalFlux

@[expose] public section


/-!
# Powers of w in a normal coordinate system

The gradient points along the first axis and has length c. The arrays
H, T and B give the second and third partials of v and the second
partials of the inverse metric. In particular the third partials are
coordinate partials. Covariant derivatives have not been interchanged.
-/

namespace PLaplace.Normal
noncomputable section
variable {ι : Type*} [Fintype ι]
variable (p l c : ℝ) (H : Option ι → Option ι → ℝ)
  (T : Option ι → Option ι → Option ι → ℝ)
  (B : Option ι → Option ι → Option ι → Option ι → ℝ)

/-- First partials of w^l. -/
def Z (i : Option ι) := l*(c^2)^(l-1)*(2*c*H none i)

/-- Diagonal second partials of w^l, in the form of gradientSq_power. -/
def X (i : Option ι) := l*(c^2)^(l-1)*w2 c H T B i +
    l*(l-1)*(c^2)^(l-2)*(2*c*H none i)^2

/-- L_p (w^l), computed from the differential of the vector flux. -/
def L := linearized p c H (Z l c H) (X l c H T B)

/-- ∇v · ∇Δ_p v. Use Δ_p v = w^q Δv + (p-2)w^(q-1)(∇v · ∇w)/2.
The derivative of the last pairing is (∑ H_0i w_i + c w_00)/2. -/
def pairing := c * fluxD p (c^2) (Bochner.tr H) (c^2*H none none)
  (2*c*H none none) (lapD c T B) (c*rowSq H + c*w2 c H T B none/2)

theorem pairing_calc (hc : 0 < c) :
    pairing p c H T B =
    (c^2)^(p/2-1) * (c*lapD c T B +
      (p-2)*(H none none*Bochner.tr H + rowSq H + w2 c H T B none/2 +
        (p-4)*H none none^2)) := by
  unfold pairing fluxD
  field_simp
  ring

theorem power_linearized (hc : 0 < c) :
    L p l c H T B = 2*l*(c^2)^(l-1)*(c^2)^(p/2-1) *
      ((∑ i, w2 c H T B i)/2 + (p-2)*w2 c H T B none/2 +
        2*(l-1)*(rowSq H+(p-2)*H none none^2) +
        (p-2)*(2*rowSq H + (Bochner.tr H+(p-4)*H none none)*H none none)) := by
  have hX (i : Option ι) :
      X l c H T B i = l*(c^2)^(l-1)*(w2 c H T B i + 4*(l-1)*H none i^2) := by
    unfold X
    rw [show l-2 = l-1-1 by ring, Real.rpow_sub_one (pow_ne_zero 2 hc.ne') (l-1)]
    field_simp
    ring
  have hZ (i : Option ι) :
      H none i*Z l c H i = l*(c^2)^(l-1)*(2*c)*H none i^2 := by unfold Z; ring
  rw [L, linearized_sum p c hc]
  simp only [hX, hZ, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold rowSq Z
  field_simp
  ring

theorem power_bochner (hc : 0 < c)
    (ht : ∀ i, T i i none = T none i i)
    (hB : ∀ a b i j, B a b i j = B b a i j)
    (hs : ∀ a b i j, B a b i j = B a b j i) :
    L p l c H T B = 2*l*(c^2)^(l-1)*((c^2)^(p/2-1) *
      (Bochner.energy H + (p-2)*rowSq H +
        2*(l-1)*(rowSq H+(p-2)*H none none^2) + c^2*ric00 B) + pairing p c H T B) := by
  rw [power_linearized p l c H T B hc, pairing_calc p c H T B hc,
    trace_w2 c H T B ht hB hs]
  ring

end
end PLaplace.Normal
