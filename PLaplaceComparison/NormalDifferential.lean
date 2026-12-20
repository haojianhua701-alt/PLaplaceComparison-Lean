module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section


/-!
# Coordinate derivatives from smooth functions

A coordinate vector is a constant vector in the model normed space.
The derivative along a line through the base point gives its directional
partial derivative.
-/
namespace PLaplace.Normal
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def part (a : E) (v : E → ℝ) (x : E) : ℝ := fderiv ℝ v x a

theorem part_regularAt {n : ℕ} {v : E → ℝ} {x : E}
    (hv : ContDiffAt ℝ (n+1 : ℕ) v x) (a : E) :
    ContDiffAt ℝ n (part a v) x := by
  exact (hv.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const

theorem part_regular {n : ℕ} {v : E → ℝ}
    (hv : ContDiff ℝ (n+1 : ℕ) v) (a : E) :
    ContDiff ℝ n (part a v) :=
  contDiff_iff_contDiffAt.mpr fun _ => part_regularAt hv.contDiffAt a

private theorem line_deriv (a x : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => x + t • a) a s := by
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const a).const_add x

theorem part_curveAt {v : E → ℝ} {x : E}
    (hv : ContDiffAt ℝ 1 v x) (a : E) :
    HasDerivAt (fun t : ℝ => v (x + t • a)) (part a v x) 0 :=
  (hv.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_deriv a x 0) (by simp)

theorem part_curve {v : E → ℝ}
    (hv : ContDiff ℝ 1 v) (a x : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => v (x + t • a)) (part a v (x+s • a)) s :=
  (hv.differentiable (by norm_num) (x+s • a)).hasFDerivAt.comp_hasDerivAt s
    (line_deriv a x s)

/-- Interchanging second partials requires only local regularity at the base point. -/
theorem part_symmAt {v : E → ℝ} {x : E}
    (hv : ContDiffAt ℝ 2 v x) (a b : E) :
    part a (part b v) x = part b (part a v) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (s t : E) : part s (part t v) x = fderiv ℝ (fderiv ℝ v) x s t := by
    unfold part
    rw [fderiv_clm_apply hd (differentiableAt_const t)]
    simp
  rw [he a b, he b a]
  exact (hv.isSymmSndFDerivAt (by simp)).eq a b

theorem part_symm {v : E → ℝ} (hv : ContDiff ℝ 2 v) (a b : E) :
    part a (part b v) = part b (part a v) := by
  funext x
  exact part_symmAt hv.contDiffAt a b

/-- The first interchange is an identity on a neighbourhood of the base point.
It may therefore be differentiated once before applying symmetry again. -/
theorem part_thirdAt {v : E → ℝ} {x : E}
    (hv : ContDiffAt ℝ 3 v x) (a b : E) :
    part a (part a (part b v)) x = part b (part a (part a v)) x := by
  have hv2 : ContDiffAt ℝ 2 v x := hv.of_le
    (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (show (2 : ℕ) ≤ 3 by decide)))
  have he : part a (part b v) =ᶠ[𝓝 x] part b (part a v) := by
    filter_upwards [hv2.eventually (by simp)] with y hy
    exact part_symmAt hy a b
  calc
    _ = part a (part b (part a v)) x := by
      change fderiv ℝ (part a (part b v)) x a = fderiv ℝ (part b (part a v)) x a
      rw [he.fderiv_eq (𝕜 := ℝ)]
    _ = _ := part_symmAt (part_regularAt (n := 2) hv a) a b

theorem part_third {v : E → ℝ} (hv : ContDiff ℝ 3 v) (a b : E) :
    part a (part a (part b v)) = part b (part a (part a v)) := by
  funext x
  exact part_thirdAt hv.contDiffAt a b

end PLaplace.Normal
