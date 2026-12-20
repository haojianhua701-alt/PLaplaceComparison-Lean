module

public import PLaplaceComparison.MetricCompatibility

@[expose] public section


/-!
# Divergence of a gradient in a coordinate chart

Differentiate the density times the raised differential and collect the
metric derivatives by columns. Their contraction gives the Christoffel
contribution in the covariant trace.
-/
namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E) {y : E} {ρ v : E → ℝ}

noncomputable def raisedFlux (ρ v : E → ℝ) (i : Option ι) (z : E) :=
  ∑ j, (ρ z * d.g i j z) * part (d.e j) v z

theorem raisedFlux_reg
    (hg : ∀ i j, ContDiffAt ℝ 1 (d.g i j) y)
    (hρ : ContDiffAt ℝ 1 ρ y) (hv : ContDiffAt ℝ 2 v y) (i : Option ι) :
    ContDiffAt ℝ 1 (d.raisedFlux ρ v i) y := by
  unfold raisedFlux
  apply ContDiffAt.sum
  intro j _
  exact (hρ.mul (hg i j)).mul (part_regularAt (n := 1) hv (d.e j))

theorem raisedFlux_deriv
    (hg : ∀ i j, ContDiffAt ℝ 1 (d.g i j) y)
    (hρ : ContDiffAt ℝ 1 ρ y) (hv : ContDiffAt ℝ 2 v y) (i : Option ι) :
    part (d.e i) (d.raisedFlux ρ v i) y =
    ∑ j, (part (d.e i) (fun z => ρ z * d.g i j z) y * part (d.e j) v y +
      (ρ y * d.g i j y) * part (d.e i) (part (d.e j) v) y) := by
  apply (part_curveAt (d.raisedFlux_reg hg hρ hv i) (d.e i)).unique
  unfold raisedFlux
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [zero_smul,add_zero] using!
    (part_curveAt (hρ.mul (hg i j)) (d.e i)).fun_mul
      (part_curveAt (part_regularAt (n := 1) hv (d.e j)) (d.e i))

private theorem place_last (F : ι → ι → ι → ℝ) :
    (∑ j, ∑ i, ∑ k, F i k j) = ∑ i, ∑ k, ∑ j, F i k j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem ordinary_div
    (hg : ∀ i j, ContDiffAt ℝ 1 (d.g i j) y)
    (hG : ∀ i j, ContDiffAt ℝ 1 (d.G i j) y)
    (hi : ∀ᶠ z in 𝓝 y, ∀ i j, (∑ k, d.g i k z * d.G k j z) = if i = j then 1 else 0)
    (hj : ∀ i j, (∑ k, d.G i k y * d.g k j y) = if i = j then 1 else 0)
    (hρ : ContDiffAt ℝ 1 ρ y)
    (hd : ∀ i, part (d.e i) ρ y =
      (ρ y / 2) * ∑ b, ∑ c, d.g b c y * part (d.e i) (d.G b c) y)
    (hv : ContDiffAt ℝ 2 v y) :
    (∑ i, part (d.e i) (d.raisedFlux ρ v i) y) = ρ y * d.lap v y := by
  have hΓ :
      (∑ i, ∑ j, part (d.e i) (fun z => ρ z * d.g i j z) y * part (d.e j) v y) =
      -ρ y * ∑ i, ∑ k, d.g i k y * ∑ j, d.Γ i k j y * part (d.e j) v y := by
    calc
      _ = ∑ j, (-ρ y * (∑ i, ∑ k, d.g i k y * d.Γ i k j y)) * part (d.e j) v y := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_mul,d.density_div hg hG hi hj hρ hd]
      _ = ∑ j, ∑ i, ∑ k, -ρ y * (d.g i k y * d.Γ i k j y) * part (d.e j) v y := by
        simp only [Finset.mul_sum,Finset.sum_mul]
      _ = ∑ i, ∑ k, ∑ j, -ρ y * (d.g i k y * d.Γ i k j y) * part (d.e j) v y :=
        place_last (fun i k j => -ρ y * (d.g i k y * d.Γ i k j y) * part (d.e j) v y)
      _ = _ := by simp only [Finset.mul_sum,mul_assoc]
  simp only [d.raisedFlux_deriv hg hρ hv,Finset.sum_add_distrib]
  rw [hΓ]
  unfold lap
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc,neg_mul,Finset.sum_neg_distrib]
  ring

end PLaplace.Normal.LocalData
