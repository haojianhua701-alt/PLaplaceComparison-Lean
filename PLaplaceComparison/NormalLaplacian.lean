module

public import PLaplaceComparison.NormalTrace

@[expose] public section


/-!
# Directional derivative of the Laplacian

All component functions are restricted to the coordinate line in the
direction `none`. Here g is the inverse metric, A i j k is the first
partial derivative in direction i of the covariant metric entry jk,
and v and u are the first and second partial derivatives of the function.
-/

namespace PLaplace.Normal
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

noncomputable def christoffel (g : Option ι → Option ι → ℝ → ℝ)
    (A : Option ι → Option ι → Option ι → ℝ → ℝ) (i j k : Option ι) (t : ℝ) : ℝ :=
  ∑ l, g k l t * ((A i j l t + A j i l t - A l i j t) / 2)

noncomputable def laplacian (g : Option ι → Option ι → ℝ → ℝ)
    (Γ : Option ι → Option ι → Option ι → ℝ → ℝ)
    (v : Option ι → ℝ → ℝ) (u : Option ι → Option ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, g i j t * (u i j t - ∑ k, Γ i j k t * v k t)

variable {g u : Option ι → Option ι → ℝ → ℝ} {v : Option ι → ℝ → ℝ}
    {Γ A : Option ι → Option ι → Option ι → ℝ → ℝ}
    {H : Option ι → Option ι → ℝ} {T : Option ι → Option ι → Option ι → ℝ}
    {B : Option ι → Option ι → Option ι → Option ι → ℝ} {c : ℝ}
    (hg : ∀ i j, g i j 0 = if i = j then 1 else 0)
    (hg' : ∀ i j, HasDerivAt (g i j) 0 0)
    (hu : ∀ i j, u i j 0 = H i j)
    (hu' : ∀ i j, HasDerivAt (u i j) (T none i j) 0)
    (hv : ∀ k, v k 0 = if k = none then c else 0)
    (hv' : ∀ k, DifferentiableAt ℝ (v k) 0)
    (hA : ∀ i j k, A i j k 0 = 0)
    (hA' : ∀ i j k, HasDerivAt (A i j k) (-B none i j k) 0)

include hg hg' hA hA' in
theorem christoffel_derivative (i j k : Option ι) :
    christoffel g A i j k 0 = 0 ∧
      HasDerivAt (christoffel g A i j k) (gammaD B none i j k) 0 := by
  constructor
  · simp [christoffel,hA]
  have hterm (l : Option ι) :
      HasDerivAt (fun t => g k l t * ((A i j l t + A j i l t - A l i j t) / 2))
        (g k l 0 * gammaD B none i j l) 0 := by
    have hd := (hg' k l).mul
      ((((hA' i j l).add (hA' j i l)).sub (hA' l i j)).div_const 2)
    simpa only [gammaD,zero_mul,zero_add,sub_eq_add_neg,neg_neg] using! hd
  have hd : HasDerivAt (christoffel g A i j k) (∑ l, g k l 0 * gammaD B none i j l) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hterm l)
  simpa [hg,ite_mul] using hd

include hg hg' hu hu' hv hv'

theorem laplacian_derivative
    (hΓ : ∀ i j k, Γ i j k 0 = 0)
    (hΓ' : ∀ i j k, HasDerivAt (Γ i j k) (gammaD B none i j k) 0) :
    laplacian g Γ v u 0 = Bochner.tr H ∧
      HasDerivAt (laplacian g Γ v u) (lapD c T B) 0 := by
  constructor
  · simp [laplacian,Bochner.tr,hΓ,hu,hg,ite_mul]
  have hconn (i j : Option ι) :
      HasDerivAt (fun t => ∑ k, Γ i j k t * v k t) (gammaD B none i j none * c) 0 := by
    have hs : HasDerivAt (fun t => ∑ k, Γ i j k t * v k t)
        (∑ k, gammaD B none i j k * v k 0) 0 := by
      apply HasDerivAt.fun_sum
      intro k _
      simpa only [hΓ,zero_mul,add_zero] using! (hΓ' i j k).mul (hv' k).hasDerivAt
    simpa [hv,mul_ite] using hs
  have hd : HasDerivAt (laplacian g Γ v u)
      (∑ i, ∑ j, g i j 0 * (T none i j - gammaD B none i j none * c)) 0 := by
    unfold laplacian
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    simpa only [zero_mul,zero_add] using! (hg' i j).mul ((hu' i j).sub (hconn i j))
  apply hd.congr_deriv
  simp [hg,ite_mul,lapD,Finset.sum_sub_distrib,mul_comm]
  rw [mul_add,Finset.mul_sum]

include hA hA' in
theorem laplacian_of_metric :
    laplacian g (christoffel g A) v u 0 = Bochner.tr H ∧
      HasDerivAt (laplacian g (christoffel g A) v u) (lapD c T B) 0 :=
  laplacian_derivative hg hg' hu hu' hv hv'
    (fun i j k => (christoffel_derivative hg hg' hA hA' i j k).1)
    (fun i j k => (christoffel_derivative hg hg' hA hA' i j k).2)

end
end PLaplace.Normal
