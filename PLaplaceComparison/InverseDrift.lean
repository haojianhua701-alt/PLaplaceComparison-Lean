module

public import PLaplaceComparison.RegularPoint

@[expose] public section


/-!
# Differentiating the inverse-variable equation

The real curves V, W and D are restrictions of v, its squared
gradient length and its p-Laplacian to the gradient axis.
-/
namespace PLaplace.Normal
open Filter Topology

theorem inverse_drift {p c w a h h' B B' : ℝ} {V W A H D : ℝ → ℝ}
    (hw : 0 < w) (h0 : c^2 = w) (hV : HasDerivAt V c 0)
    (w0 : W 0 = w) (hW : HasDerivAt W (2*c*a) 0)
    (hh : H (V 0) = h) (dh : HasDerivAt H h' (V 0))
    (hb : A (V 0) = B) (db : HasDerivAt A B' (V 0))
    (he : D =ᶠ[𝓝 (0:ℝ)] fun t => H (V t) * W t ^ (p/2) + A (V t)*(1-W t^(p/2))) :
    w^(1-p/2)*(c * deriv D 0) =
      h'*w^2 + B'*(w^(2-p/2)-w^2) + p*(h-B)*w*a := by
  have hp := hW.rpow_const (p := p/2) (Or.inl (show W 0 ≠ 0 by rw [w0]; exact hw.ne'))
  have hd := (((dh.comp 0 hV).mul hp).add
    ((db.comp 0 hV).mul (hp.const_sub 1))).congr_of_eventuallyEq he
  have h1 : w^(1-p/2) * w^(p/2) = w := by
    rw [← Real.rpow_add hw,sub_add_cancel,Real.rpow_one]
  have h2 : w^(1-p/2) * w^(p/2-1) = 1 := by
    rw [← Real.rpow_add hw,show 1-p/2+(p/2-1) = 0 by ring,Real.rpow_zero]
  have h3 : w^(2-p/2) = w^(1-p/2)*w := by
    rw [← Real.rpow_add_one hw.ne',show 1-p/2+1 = 2-p/2 by ring]
  rw [hd.deriv]
  simp only [Function.comp_apply,hh,hb,w0]
  calc
    _ = h'*c^2*(w^(1-p/2)*w^(p/2)) +
        B'*(c^2*w^(1-p/2)-c^2*(w^(1-p/2)*w^(p/2))) +
        p*(h-B)*c^2*a*(w^(1-p/2)*w^(p/2-1)) := by ring
    _ = _ := by rw [h1,h2,h3,h0]; ring

theorem drift_at_max {p c h' B' : ℝ} {V W A H D : ℝ → ℝ}
    (h0 : c^2 = 1) (hV : HasDerivAt V c 0)
    (w0 : W 0 = 1) (hW : HasDerivAt W 0 0)
    (dh : HasDerivAt H h' (V 0)) (db : HasDerivAt A B' (V 0))
    (he : D =ᶠ[𝓝 (0:ℝ)] fun t => H (V t) * W t ^ (p/2) + A (V t)*(1-W t^(p/2))) :
    c * deriv D 0 = h' := by
  have hW' : HasDerivAt W (2*c*0) 0 := by simpa using hW
  simpa using inverse_drift zero_lt_one h0 hV w0 hW' rfl dh rfl db he

end PLaplace.Normal
