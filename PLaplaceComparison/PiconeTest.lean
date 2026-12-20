module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section


/-!
# The test function in the Picone estimate

At an arbitrary point x, A x maps a differential to a vector.
The calculation uses only linearity of this map. The root at η = 0
causes no loss of differentiability of the scalar power for p > 1.
-/
namespace PLaplace.Picone
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def grad (A : E → (E →L[ℝ] ℝ) →L[ℝ] F) (u : E → ℝ) (x : E) :=
  A x (fderiv ℝ u x)

noncomputable def test (p : ℝ) (u η : E → ℝ) (x : E) :=
  η x ^ p * u x ^ (1-p)

variable {p : ℝ} {u η : E → ℝ} {x : E}

omit [NormedSpace ℝ E] in
theorem test_compact (hp : 1 < p) (hη : HasCompactSupport η) :
    HasCompactSupport (test p u η) := by
  apply hη.mono
  intro y hy
  change η y ≠ 0
  intro hz
  apply hy
  rw [test,hz,Real.zero_rpow (zero_lt_one.trans hp).ne',zero_mul]

theorem test_local {L : ℝ≥0} (hp : 1 < p) (hu : ∀ x, 0 < u x)
    (hu' : ContDiff ℝ 1 u) (hη : LipschitzWith L η) :
    LocallyLipschitz (test p u η) := by
  have h1 : ContDiff ℝ 1 (fun y : ℝ => y^p) :=
    ContDiff.rpow_const_of_le (m := 1) contDiff_id (by simpa using hp.le)
  have h2 : ContDiff ℝ 1 (fun y => u y ^ (1-p)) :=
    hu'.rpow_const_of_ne fun y => (hu y).ne'
  have hm : ContDiff ℝ 1 (fun y : ℝ × ℝ => y.1 * y.2) :=
    contDiff_fst.mul contDiff_snd
  exact hm.locallyLipschitz.comp
    ((h1.locallyLipschitz.comp hη.locallyLipschitz).prodMk h2.locallyLipschitz)

theorem test_diff (hp : 1 < p) (hu : 0 < u x) (hu' : DifferentiableAt ℝ u x)
    (hη : DifferentiableAt ℝ η x) : DifferentiableAt ℝ (test p u η) x :=
  (hη.rpow_const (p := p) (Or.inr hp.le)).mul
    (hu'.rpow_const (p := 1-p) (Or.inl hu.ne'))

theorem grad_test (A : E → (E →L[ℝ] ℝ) →L[ℝ] F) (hp : 1 < p)
    (hu : 0 < u x) (hu' : DifferentiableAt ℝ u x) (hη : DifferentiableAt ℝ η x) :
    grad A (test p u η) x =
      (p * η x ^ (p-1) * u x ^ (1-p)) • grad A η x +
      (η x ^ p * ((1-p) * u x ^ (-p))) • grad A u x := by
  have h1 := hη.hasFDerivAt.rpow_const (p := p) (Or.inr hp.le)
  have h2 := hu'.hasFDerivAt.rpow_const (p := 1-p) (Or.inl hu.ne')
  have hd := (h1.fun_mul h2).fderiv
  unfold grad test
  rw [hd,show 1-p-1 = -p by ring,map_add,map_smul,map_smul,map_smul,map_smul,
    smul_smul,smul_smul,add_comm,mul_comm (u x ^ (1-p))]

end PLaplace.Picone
