module

public import PLaplaceComparison.Bochner
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section


/-!
# The two differentiated fluxes at a regular point

In a normal chart, put q = p/2 - 1. Both div(w^q A grad ψ) and
the gradient of Δ_p v use directional derivatives of expressions of
the form w^q a + (p-2) w^(q-1) b. First differentiate for arbitrary
real paths, then evaluate the sum of the coordinate derivatives.
-/

namespace PLaplace.Normal
noncomputable section

def fluxD (p w a b W A B : ℝ) : ℝ :=
  w ^ (p/2-1) * (A + (p/2-1) * W / w * a +
    (p-2)/w * (B + (p/2-2) * W / w * b))

theorem fluxD_correct {w a b : ℝ → ℝ} {t W A B : ℝ}
    (p : ℝ) (hw : 0 < w t)
    (dw : HasDerivAt w W t) (da : HasDerivAt a A t) (db : HasDerivAt b B t) :
    HasDerivAt (fun r => w r ^ (p/2-1) * a r + (p-2) * w r ^ (p/2-2) * b r)
      (fluxD p (w t) (a t) (b t) W A B) t := by
  have h := ((dw.rpow_const (p := p/2-1) (Or.inl hw.ne')).mul da).add
    (((dw.rpow_const (p := p/2-2) (Or.inl hw.ne')).const_mul (p-2)).mul db)
  convert h using 1
  unfold fluxD
  rw [show p/2-1-1 = p/2-2 by ring,
      Real.rpow_sub_one hw.ne' (p/2-2),
      show p/2-2 = p/2-1-1 by ring, Real.rpow_sub_one hw.ne' (p/2-1)]
  field_simp
  ring

variable {ι : Type*} [Fintype ι]

def along (i : Option ι) (x : ℝ) := i.elim x (fun _ => 0)

theorem along_sum (x : ℝ) : (∑ i : Option ι, along i x) = x := by
  simp [Fintype.sum_option, along]

/-- Coordinate divergence. The scalar ψ has first derivatives Z and
diagonal second derivatives X. The first axis is the gradient axis.
Only the derivative in this axis of grad v · grad ψ is needed. -/
def linearized (p c : ℝ) (H : Option ι → Option ι → ℝ)
    (Z X : Option ι → ℝ) : ℝ :=
  ∑ i, fluxD p (c^2) (Z i) (along i (c^2 * Z none))
    (2*c*H none i) (X i)
    (H i i * (c*Z none) + along i (c*((∑ j, H none j * Z j) + c*X none)))

theorem linearized_sum (p c : ℝ) (hc : 0 < c) (H : Option ι → Option ι → ℝ)
    (Z X : Option ι → ℝ) :
    linearized p c H Z X =
    (c^2)^(p/2-1) * ((∑ i, X i) + (p-2) * X none + (p-2)/c *
      (2*(∑ j, H none j * Z j) + (Bochner.tr H + (p-4) * H none none) * Z none)) := by
  let d := ∑ j, H none j * Z j
  let r := (p-2) * X none + (p-2)/c * (d+(p-4)*H none none * Z none)
  have aux (i : Option ι) :
      fluxD p (c^2) (Z i) (along i (c^2 * Z none))
        (2*c*H none i) (X i) (H i i * (c*Z none) + along i (c*(d+c*X none))) =
      (c^2)^(p/2-1) * (X i + (p-2)/c * (H none i * Z i + H i i * Z none) + along i r) := by
    cases i <;> simp only [along, Option.elim, fluxD, r] <;> field_simp <;> ring
  unfold linearized
  unfold d at aux
  simp_rw [aux]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, along_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  unfold r d Bochner.tr
  ring

end
end PLaplace.Normal
