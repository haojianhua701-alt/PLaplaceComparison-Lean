module

public import PLaplaceComparison.FieldCalculus
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section


/-!
# Differentiating the Riemannian volume density in a coordinate chart

We differentiate the determinant along a line by the Leibniz formula.
Each derivative replaces a single row. Expanding that row in the
original rows leaves only its diagonal coefficient. The metric at the
base point need not be the identity.
-/
namespace PLaplace.Normal
open Finset

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def density (G : ι → ι → E → ℝ) (x : E) :=
  Real.sqrt (Matrix.det (Matrix.of fun i j => G i j x))

private theorem det_by_rows (A : Matrix ι ι ℝ) :
    A.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose A,Matrix.det_apply']
  rfl

/-- The derivative is the sum of determinants with one row replaced. -/
theorem det_curve (A : ℝ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ)
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) :
    HasDerivAt (fun t => (A t).det) (∑ i, ((A 0).updateRow i (B i)).det) 0 := by
  simp_rw [det_by_rows]
  rw [Finset.sum_comm]
  apply HasDerivAt.fun_sum
  intro σ _
  rw [← Finset.mul_sum]
  apply HasDerivAt.const_mul
  have hd := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => A t i (σ i)) (f' := fun i => B i (σ i)) (fun i _ => h i (σ i))
  apply hd.congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Matrix.updateRow_self,smul_eq_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Matrix.updateRow_ne (Finset.mem_erase.mp hj).1]

/-- The coefficient of the replaced row follows from the inverse identity. -/
private theorem det_row_coefficient (A C : Matrix ι ι ℝ) (i : ι) (v : ι → ℝ)
    (hi : ∀ i j, (∑ k, C i k * A k j) = if i = j then 1 else 0) :
    (A.updateRow i v).det = (∑ j, v j * C j i) * A.det := by
  let c := fun k => ∑ j, v j * C j k
  have hv : (∑ k, (c k) • A k) = v := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc,← Finset.mul_sum,hi]
    simp [mul_ite]
  have ht := A.det_updateRow_sum i c
  rw [hv] at ht
  exact ht

/-- Logarithmic derivative of the metric determinant along a. -/
theorem metric_det_deriv {G g : ι → ι → E → ℝ} {x : E} (a : E)
    (hG : ∀ i j, ContDiffAt ℝ 1 (G i j) x) (hg : ∀ i j, g i j = g j i)
    (hi : ∀ i j, (∑ k, g i k x * G k j x) = if i = j then 1 else 0) :
    HasDerivAt (fun t : ℝ => Matrix.det (Matrix.of fun i j => G i j (x + t • a)))
      (Matrix.det (Matrix.of fun i j => G i j x) *
        ∑ b, ∑ c, g b c x * part a (G b c) x) 0 := by
  let A := fun t : ℝ => Matrix.of fun i j => G i j (x + t • a)
  let B := Matrix.of fun i j => part a (G i j) x
  let C := Matrix.of fun i j => g i j x
  have hd := det_curve A B (fun i j => part_curveAt (hG i j) a)
  have he : A 0 = Matrix.of fun i j => G i j x := by simp [A]
  have hCA : ∀ i j, (∑ k, C i k * A 0 k j) = if i = j then 1 else 0 := by
    rw [he]
    exact hi
  apply hd.congr_deriv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [det_row_coefficient (A 0) C i (B i) hCA,he,mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change part a (G i j) x * g j i x = _
  rw [hg j i,mul_comm]

theorem density_deriv {G g : ι → ι → E → ℝ} {x : E} (a : E)
    (hG : ∀ i j, ContDiffAt ℝ 1 (G i j) x) (hg : ∀ i j, g i j = g j i)
    (hi : ∀ i j, (∑ k, g i k x * G k j x) = if i = j then 1 else 0)
    (hd : 0 < Matrix.det (Matrix.of fun i j => G i j x)) :
    ContDiffAt ℝ 1 (density G) x ∧
    part a (density G) x = (density G x / 2) * ∑ b, ∑ c, g b c x * part a (G b c) x := by
  let D := fun y => Matrix.det (Matrix.of fun i j => G i j y)
  have hp : 0 < D x := hd
  have hD : ContDiffAt ℝ 1 D x := by
    unfold D
    simp_rw [det_by_rows]
    apply ContDiffAt.sum
    intro σ _
    apply ContDiffAt.mul contDiffAt_const
    exact contDiffAt_prod (f := fun i => G i (σ i)) fun i _ => hG i (σ i)
  have he : density G = fun y => (D y) ^ (1/2:ℝ) := by
    funext y
    exact Real.sqrt_eq_rpow _
  rw [he]
  have hr : ContDiffAt ℝ 1 (fun y => (D y) ^ (1/2:ℝ)) x :=
    hD.rpow_const_of_ne hp.ne'
  refine ⟨hr,?_⟩
  have h0 : D (x + (0:ℝ) • a) = D x := by rw [zero_smul,add_zero]
  have hder : HasDerivAt (fun t : ℝ => D (x+t • a))
      (D x * ∑ b, ∑ c, g b c x * part a (G b c) x) 0 :=
    metric_det_deriv a hG hg hi
  have hpow := hder.rpow_const (p := (1/2:ℝ)) (Or.inl (h0.trans_ne hp.ne'))
  rw [h0,Real.rpow_sub_one hp.ne' (1/2:ℝ)] at hpow
  rw [(part_curveAt hr a).unique hpow]
  field_simp

end PLaplace.Normal
