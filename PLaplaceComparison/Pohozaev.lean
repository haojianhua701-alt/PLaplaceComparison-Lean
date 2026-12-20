module

public import PLaplaceComparison.Radial
public import PLaplaceComparison.Critical

@[expose] public section


/-!
# The Euclidean radial balance laws

The source term, speed and primitive are functions. Derivatives of the
energy and the quotient are derived from the divergence equation on r > 0.
The exponent m is the dimension minus one.
-/
noncomputable section
namespace PLaplace.Pohozaev
open Set Filter Topology

def flux (m : ℕ) (p : ℝ) (Y : ℝ → ℝ) (r : ℝ) := r^m * Y r ^ (p-1)
def E (m : ℕ) (p : ℝ) (U : ℝ → ℝ) (r : ℝ) :=
  r ^ ((m : ℝ) + 1 - p) * U r ^ p
def Z (m : ℕ) (p : ℝ) (U Y : ℝ → ℝ) (r : ℝ) :=
  flux m p Y r * U r / E m p U r
def P (m : ℕ) (p a : ℝ) (J U Y : ℝ → ℝ) (r : ℝ) :=
  r^(m+1) * ((p-1)/p * Y r ^ p + J (U r)) - a * (flux m p Y r * U r)

variable {m : ℕ} {p a r : ℝ} {f U Y J : ℝ → ℝ}

/-- The weighted divergence equation determines the derivative of the speed power. -/
theorem velocity_deriv (h : Radial m p id f U Y) (hr : 0 < r) :
    HasDerivAt (fun t => Y t ^ (p - 1))
      (f (U r) - (m : ℝ)/r * Y r ^ (p-1)) r := by
  have hF : HasDerivAt (flux m p Y) (r^m * f (U r)) r := h.flux r hr
  have d := hF.div (hasDerivAt_pow m r) (pow_ne_zero m hr.ne')
  have hm : r^(m-1) = r^m / r := by
    rw [eq_div_iff hr.ne', ← pow_succ, Nat.sub_add_cancel h.hm]
  rw [hm] at d
  have de : (r^m * f (U r) * r^m - flux m p Y r * ((m : ℝ) * (r^m / r))) / (r^m)^2 =
      f (U r) - (m : ℝ)/r * Y r ^ (p-1) := by
    unfold flux
    field_simp

  rw [de] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  exact (mul_div_cancel_left₀ _ (pow_ne_zero m hx.ne')).symm

/-- The kinetic energy can be differentiated without postulating Y'. -/
theorem kinetic_deriv (h : Radial m p id f U Y) (hr : 0 < r) (hy : 0 < Y r) :
    HasDerivAt (fun t => (p-1)/p * Y t ^ p)
      (Y r * (f (U r) - (m : ℝ)/r * Y r ^ (p-1))) r := by
  have hp : 0 < p := zero_lt_one.trans h.hp
  have hd : 0 < p-1 := sub_pos.mpr h.hp
  have H := ((velocity_deriv h hr).rpow_const (p := p/(p-1))
    (Or.inl (Real.rpow_pos_of_pos hy (p-1)).ne')).const_mul ((p-1)/p)
  have ha : (Y r ^ (p-1)) ^ (p/(p-1) - 1) = Y r := by
    rw [← Real.rpow_mul hy.le, show (p-1) * (p/(p-1)-1) = 1 by field_simp; ring,
      Real.rpow_one]
  rw [ha] at H
  have he : (p-1)/p * ((f (U r) - (m : ℝ)/r * Y r ^ (p-1)) * (p/(p-1)) * Y r) =
      Y r * (f (U r) - (m : ℝ)/r * Y r ^ (p-1)) := by field_simp
  rw [he] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  rw [← Real.rpow_mul (h.nonneg x hx.le), show (p-1)*(p/(p-1))=p by field_simp]

/-- Equation (3.10) in the Euclidean variable. -/
theorem energy_deriv (h : Radial m p id f U Y) (hr : 0 < r) (hy : 0 < Y r)
    (hJ : HasDerivAt J (f (U r)) (U r)) (ha : a*p = (m : ℝ)+1-p) :
    HasDerivAt (P m p a J U Y)
      (r^m * (((m : ℝ)+1) * J (U r) - a * (U r * f (U r)))) r := by
  have hd := (kinetic_deriv h hr hy).fun_add (hJ.comp r (h.du r hr))
  have hF : HasDerivAt (flux m p Y) (r^m * f (U r)) r := h.flux r hr
  have he := ((hasDerivAt_pow (m+1) r).fun_mul hd).fun_sub ((hF.fun_mul (h.du r hr)).const_mul a)
  refine he.congr_deriv (Eq.symm ?_)
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Function.comp_apply,
    pow_succ, flux, Real.rpow_sub_one hy.ne']
  have hp : 0 < p := zero_lt_one.trans h.hp
  rw [(eq_div_iff hp.ne').mpr ha]
  field_simp
  ring

theorem E_pos (h : Radial m p id f U Y) (hr : 0 < r) : 0 < E m p U r :=
  mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos (h.pos r hr.le) _)

theorem E_deriv (h : Radial m p id f U Y) (hr : 0 < r) :
    HasDerivAt (E m p U)
      (E m p U r * (((m : ℝ)+1-p)/r - p * Y r / U r)) r := by
  have hu := h.pos r hr.le
  have hd := (Real.hasDerivAt_rpow_const (p := (m : ℝ)+1-p) (Or.inl hr.ne')).fun_mul
    ((h.du r hr).rpow_const (p := p) (Or.inl hu.ne'))
  refine hd.congr_deriv (Eq.symm ?_)
  unfold E
  rw [Real.rpow_sub_one hr.ne' ((m : ℝ)+1-p), Real.rpow_sub_one hu.ne']
  field_simp
  ring

/-- The logarithmic slope power Z has a balance law independent of f'. -/
theorem quotient_deriv (h : Radial m p id f U Y) (hr : 0 < r) (hy : 0 < Y r)
    (J : ℝ → ℝ) (ha : a*p = (m : ℝ)+1-p) :
    HasDerivAt (Z m p U Y)
      ((p * P m p a J U Y r + r^(m+1) * (U r * f (U r)) -
         p * (r^(m+1) * J (U r))) / (E m p U r * r)) r := by
  have hF : HasDerivAt (flux m p Y) (r^m * f (U r)) r := h.flux r hr
  have hd := (hF.fun_mul (h.du r hr)).fun_div (E_deriv h hr) (E_pos h hr).ne'
  have hu := h.pos r hr.le
  have hp := zero_lt_one.trans h.hp
  have he := E_pos h hr
  refine hd.congr_deriv (Eq.symm ?_)
  unfold P flux
  rw [pow_succ, Real.rpow_sub_one hy.ne', ← ha]
  field_simp
  ring

end PLaplace.Pohozaev

end
