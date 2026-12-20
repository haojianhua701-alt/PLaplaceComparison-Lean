module

public import PLaplaceComparison.JetDivergence
public import PLaplaceComparison.JetComposition
public import PLaplaceComparison.ExpPullback
public import PLaplaceComparison.CorrectionPrimitive
public import PLaplaceComparison.SlopeEquation

@[expose] public section


/-! # Lemma 2.3 on the regular locus
Write u = exp(-V) so that V = -log u. The hypothesis is the equation
for u. The gradient identity for V and both derivatives of the integral
in Z are consequences. No sign hypothesis on f is used.
-/

namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)
open Set MeasureTheory

noncomputable def corrected (p a : ℝ) (f : ℝ → ℝ) (y : E) :=
  (d.W y)^(p/2)/p - (∫ t in a..d.V y, source p expNeg f t)/(p-1)

theorem lemma_2_3 {p a : ℝ} {f : ℝ → ℝ} (hp : 1 < p)
    (hf : ∀ s ∈ uIcc a (d.V d.x), ContDiffAt ℝ 1 f (expNeg s))
    (he : ∀ᶠ y in 𝓝 d.x, -d.pOp p (expNeg ∘ d.V) y = f (expNeg (d.V y))) :
    d.divLinear p (d.corrected p a f) =
      d.W d.x ^ (p-2) * (weightedEnergy p d.chart.H + d.c^2*ric00 d.chart.B) +
      p*(p-1)*d.W d.x ^ (p/2-1)*(d.c * part (d.e none) (d.corrected p a f) d.x) +
      source p expNeg f (d.V d.x)*d.W d.x ^ (p/2) - source p expNeg f (d.V d.x)^2 := by
  let A := source p expNeg f
  let Y := fun x => ∫ t in a..x, A t
  have hall (s : ℝ) (hs : s ∈ uIcc a (d.V d.x)) : ContDiffAt ℝ 1 A s :=
    (smooth_rate p (exp_smooth s) (exp_deriv_neg s) (hf s hs)).1
  have hi : IntervalIntegrable A volume a (d.V d.x) :=
    (continuousOn_of_forall_continuousAt fun s hs => (hall s hs).continuousAt).intervalIntegrable
  have hA := hall (d.V d.x) right_mem_uIcc
  obtain ⟨hY,hy,hy'⟩ := primitive_jet hi hA
  change ContDiffAt ℝ 2 Y (d.V d.x) at hY
  change deriv Y (d.V d.x) = A (d.V d.x) at hy
  change deriv (deriv Y) (d.V d.x) = deriv A (d.V d.x) at hy'
  have hX := d.power_reg (p/2)
  have hZ : ContDiffAt ℝ 2 (d.corrected p a f) d.x :=
    (hX.div_const p).sub ((hY.comp d.x d.smooth_V).div_const (p-1))
  have hL : d.divLinear p (d.corrected p a f) =
      (d.W d.x ^ (p-2) * (weightedEnergy p d.chart.H + d.c^2*ric00 d.chart.B) +
        d.W d.x ^ (p/2-1)*(d.c * deriv (d.pLaplacian p) 0)) -
      (p-1)*(deriv A (d.V d.x)*d.W d.x ^ (p/2)+A (d.V d.x)*d.pLaplacian p 0)/(p-1) := by
    rw [← d.lin_eq_div p hZ]
    exact (d.lin_sub_div p p (p-1) hX (hY.comp d.x d.smooth_V)).trans (by
      rw [d.lin_W,d.lin_comp p hY,hy,hy',(d.lemma_2_1 p hp).2.1])
  have hDh : HasDerivAt Y (A (d.V d.x)) (d.V d.x) := by
    rw [← hy]
    exact (hY.differentiableAt (by norm_num)).hasDerivAt
  have hDz := part_curveAt (hZ.of_le (by norm_num)) (d.e none)
  rw [← hDz.deriv]
  refine log_cancel (Y:=Y) hp d.w_pos d.W_value.symm d.line_V
    (curve_twice hX (d.e none)).2.1.differentiableAt ?_ ?_ ?_ ?_ (d.log_axis he)
    (Filter.EventuallyEq.rfl) hL
  · simp
  · simp only [zero_smul, add_zero]
    exact (hA.differentiableAt (by norm_num)).hasDerivAt
  · simp
  · simpa using hDh

end
end PLaplace.Normal.LocalData
