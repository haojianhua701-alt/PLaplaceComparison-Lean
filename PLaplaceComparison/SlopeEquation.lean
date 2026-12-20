module

public import PLaplaceComparison.RegularPoint

@[expose] public section


/-!
# Cancellation for the logarithmic change of variables

Along the gradient axis, D is the p-Laplacian of V and X is the p-th
power of its gradient length. Y is a primitive of the source A.
Differentiate the equation and the corrected quantity Z at the point.
The terms involving the derivative of A cancel in the linearized equation.
-/
namespace PLaplace.Normal
open Filter Topology

theorem log_cancel {p c w h h' M L : ℝ} {D V X Y Z A : ℝ → ℝ}
    (hp : 1 < p) (hw : 0 < w) (hc : c^2 = w)
    (hV : HasDerivAt V c 0) (hX : DifferentiableAt ℝ X 0)
    (h0 : X 0 = w^(p/2)) (ha : HasDerivAt A h' (V 0)) (hb : A (V 0) = h)
    (hy : HasDerivAt Y h (V 0))
    (he : D =ᶠ[𝓝 (0:ℝ)] fun t => (p-1)*X t + A (V t))
    (hz : Z =ᶠ[𝓝 (0:ℝ)] fun t => X t / p - Y (V t)/(p-1))
    (hL : L = (w^(p-2)*M + w^(p/2-1)*(c*deriv D 0)) -
      (p-1)*(h'*w^(p/2)+h*D 0)/(p-1)) :
    L = w^(p-2)*M+p*(p-1)*w^(p/2-1)*(c*deriv Z 0)+h*w^(p/2)-h^2 := by
  have hd : deriv D 0 = (p-1)*deriv X 0 + h'*c :=
    (((hX.hasDerivAt.const_mul (p-1)).add (ha.comp 0 hV)).congr_of_eventuallyEq he).deriv
  have hZ : deriv Z 0 = deriv X 0 / p - h*c/(p-1) :=
    (((hX.hasDerivAt.div_const p).sub ((hy.comp 0 hV).div_const (p-1))).congr_of_eventuallyEq hz).deriv
  have hD : D 0 = (p-1)*w^(p/2)+h := by
    rw [he.eq_of_nhds,h0,hb]
  have hwc : w^(p/2-1)*c^2 = w^(p/2) := by
    rw [hc,← Real.rpow_add_one hw.ne',sub_add_cancel]
  have hp0 := (zero_lt_one.trans hp).ne'
  have hp1 := (sub_pos.mpr hp).ne'
  rw [hL,hd,hD,hZ,← hwc]
  field_simp
  ring

end PLaplace.Normal
