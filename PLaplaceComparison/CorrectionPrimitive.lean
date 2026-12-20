module

public import PLaplaceComparison.RegularPoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


/-!
# The correction term in the logarithmic estimate

Only integrability between the reference height and the evaluation
height is needed. Local C¹ regularity supplies the additional integral
over the short interval used in the fundamental theorem of calculus.
-/
namespace PLaplace.Normal
open Filter Set Topology MeasureTheory

theorem primitive_jet {h : ℝ → ℝ} {a t : ℝ}
    (hint : IntervalIntegrable h MeasureTheory.volume a t) (hh : ContDiffAt ℝ 1 h t) :
    ContDiffAt ℝ 2 (fun x => ∫ s in a..x, h s) t ∧
    deriv (fun x => ∫ s in a..x, h s) t = h t ∧
    deriv (deriv (fun x => ∫ s in a..x, h s)) t = deriv h t := by
  let F := fun x => ∫ s in a..x, h s
  obtain ⟨l,u,ht,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hh.eventually (by simp))
  have hc (x : ℝ) (hx : x ∈ Ioo l u) : ContinuousAt h x :=
    (show ContDiffAt ℝ 1 h x from hu hx).continuousAt
  have hd (x : ℝ) (hx : x ∈ Ioo l u) : HasDerivAt F (h x) x := by
    have hcx := (continuousOn_of_forall_continuousAt hc).mono
      (ordConnected_Ioo.uIcc_subset ht hx)
    have hi : IntervalIntegrable h volume a x := hint.trans hcx.intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hc x hx) (hc x hx)
  have he : deriv F =ᶠ[𝓝 t] h := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact (hd x hx).deriv
  refine ⟨?_,(hd t ht).deriv,he.deriv_eq⟩
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨fun x => (1 : ℝ →L[ℝ] ℝ).smulRight (h x),
    ⟨Ioo l u,isOpen_Ioo.mem_nhds ht,fun x hx => (hd x hx).hasFDerivAt⟩,?_⟩
  exact contDiffAt_const.smulRight hh

end PLaplace.Normal
