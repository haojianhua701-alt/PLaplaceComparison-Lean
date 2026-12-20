module

public import PLaplaceComparison.NormalDifferential
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


/-!
# Second derivatives of a scalar along a coordinate line

On a neighborhood of zero the derivative of the restricted scalar
equals its directional derivative evaluated along the same line.
This neighborhood identity permits differentiating once more at zero.
-/

namespace PLaplace.Normal
open Filter Topology

theorem curve_twice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {v : E → ℝ} (hv : ContDiffAt ℝ 2 v x) (a : E) :
    (∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (fun s : ℝ => v (x + s • a)) t) ∧
      HasDerivAt (fun s : ℝ => v (x + s • a)) (part a v x) 0 ∧
      HasDerivAt (deriv (fun s : ℝ => v (x + s • a))) (part a (part a v) x) 0 := by
  have hv' : ContDiffAt ℝ 1 v x := hv.of_le (by norm_num)
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • a) a t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const a).const_add x
  have hlim : Tendsto (fun s : ℝ => x + s • a) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (hline 0).continuousAt.tendsto
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s : ℝ => v (x + s • a))
      (part a v (x + t • a)) t := by
    filter_upwards [hlim.eventually (hv'.eventually (by simp))] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
  refine ⟨hd.mono (fun _ ht => ht.differentiableAt), part_curveAt hv' a, ?_⟩
  have hp : ContDiffAt ℝ 1 (part a v) x := part_regularAt (n := 1) hv a
  exact (part_curveAt hp a).congr_of_eventuallyEq (hd.mono (fun _ ht => ht.deriv))

end PLaplace.Normal
