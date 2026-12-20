module

public import PLaplaceComparison.RegularPoint

@[expose] public section


/-! # Differentiation under a change of dependent variable in a chart
The metric and Christoffel symbols are evaluated at a variable point.
In particular, the normal-coordinate simplifications at the base point
are never used to differentiate an identity on the neighborhood. -/
namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)

noncomputable def Q (v : E → ℝ) (y : E) :=
  ∑ i, ∑ j, d.g i j y * part (d.e i) v y * part (d.e j) v y

noncomputable def Γ (i j k : Option ι) (y : E) :=
  ∑ l, d.g k l y * ((part (d.e i) (d.G j l) y + part (d.e j) (d.G i l) y -
    part (d.e l) (d.G i j) y) / 2)

noncomputable def lap (v : E → ℝ) (y : E) :=
  ∑ i, ∑ j, d.g i j y * (part (d.e i) (part (d.e j) v) y -
    ∑ k, d.Γ i j k y * part (d.e k) v y)

noncomputable def drift (v : E → ℝ) (y : E) :=
  ∑ i, (∑ j, d.g i j y * part (d.e j) v y) * part (d.e i) (d.Q v) y

/-- Non-divergence formula at a regular point, before specializing the axes. -/
noncomputable def pOp (p : ℝ) (v : E → ℝ) (y : E) :=
  d.Q v y ^ (p/2-1) * d.lap v y +
    (p-2) * d.Q v y ^ (p/2-2) * (d.drift v y / 2)

theorem pOp_axis (p t : ℝ) :
    d.pOp p d.V (d.x + t • d.e none) = d.pLaplacian p t := by
  have h : (fun y => d.W y ^ (1 : ℝ)) = d.Q d.V := by
    funext y
    rw [Real.rpow_one]
    rfl
  unfold pLaplacian P
  rw [h]
  rfl

theorem smooth_V : ContDiffAt ℝ 2 d.V d.x :=
  d.hv.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (show (2 : ℕ) ≤ 3 by decide)))

theorem smooth_W : ContDiffAt ℝ 2 d.W d.x := by simpa using d.power_reg 1

theorem w_pos : 0 < d.W d.x := by rw [d.W_value]; exact sq_pos_of_pos d.hc

theorem q_reg {y : E} {v : E → ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 1 (d.g i j) y) (hv : ContDiffAt ℝ 2 v y) :
    ContDiffAt ℝ 1 (d.Q v) y := by
  unfold Q
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((hg i j).mul (part_regularAt (n:=1) hv _)).mul (part_regularAt (n:=1) hv _)

variable {y : E} {v : E → ℝ} {U : ℝ → ℝ}

theorem part_comp (hv : ContDiffAt ℝ 1 v y) (hu : ContDiffAt ℝ 1 U (v y)) (a : E) :
    part a (U ∘ v) y = deriv U (v y) * part a v y := by
  have h := part_curveAt hv a
  have ht := (hu.differentiableAt (by norm_num)).hasDerivAt.comp_of_eq 0 h
    (by simp : v y = v (y + (0:ℝ) • a))
  exact (part_curveAt (hu.comp y hv) a).unique ht

theorem part_comp_two (hv : ContDiffAt ℝ 2 v y) (hu : ContDiffAt ℝ 2 U (v y)) (a b : E) :
    part a (part b (U ∘ v)) y =
      deriv (deriv U) (v y) * part a v y * part b v y +
      deriv U (v y) * part a (part b v) y := by
  have hv₁ : ContDiffAt ℝ 1 v y := hv.of_le (by norm_num)
  have hu₁ : ContDiffAt ℝ 1 U (v y) := hu.of_le (by norm_num)
  have he : part b (U ∘ v) =ᶠ[𝓝 y] fun z => deriv U (v z) * part b v z := by
    filter_upwards [hv₁.eventually (by simp),
      hv.continuousAt.eventually (hu₁.eventually (by simp))] with z hvz huz
    exact part_comp hvz huz b
  have hdu : ContDiffAt ℝ 1 (deriv U) (v y) := part_regularAt (n:=1) hu 1
  have h := (part_curveAt (hdu.comp y hv₁) a).mul
    (part_curveAt (part_regularAt (n:=1) hv b) a)
  simp only [part_comp hv₁ hdu, zero_smul, add_zero, Function.comp_apply] at h
  unfold part at he ⊢
  rw [he.fderiv_eq]
  exact (part_curveAt ((hdu.comp y hv₁).mul (part_regularAt (n:=1) hv b)) a).unique h

theorem q_comp (hv : ContDiffAt ℝ 1 v y) (hu : ContDiffAt ℝ 1 U (v y)) :
    d.Q (U ∘ v) y = (deriv U (v y))^2 * d.Q v y := by
  unfold Q
  simp only [part_comp hv hu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem lap_comp (hv : ContDiffAt ℝ 2 v y) (hu : ContDiffAt ℝ 2 U (v y)) :
    d.lap (U ∘ v) y =
      deriv (deriv U) (v y) * d.Q v y + deriv U (v y) * d.lap v y := by
  have h (i j : Option ι) :
      (∑ k, d.Γ i j k y * part (d.e k) (U ∘ v) y) =
      deriv U (v y) * ∑ k, d.Γ i j k y * part (d.e k) v y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [part_comp (hv.of_le (by norm_num)) (hu.of_le (by norm_num))]
    ring
  unfold lap Q
  simp only [h,part_comp_two hv hu, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  ring

end
end PLaplace.Normal.LocalData
