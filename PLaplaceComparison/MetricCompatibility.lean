module

public import PLaplaceComparison.FieldCalculus

@[expose] public section


/-!
# Differentiation of the inverse metric and the volume density

The products gG and Gg are used in opposite orders. Differentiating
the first product gives the equation for a row of the inverse metric.
Multiplication on the right by g then identifies each entry. Contracting
the result with the volume density recovers the Christoffel term.
-/
namespace PLaplace.Normal
open Filter Topology
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem inverse_first_at [DecidableEq ι] {g G : ι → ι → E → ℝ} {x : E} (a : E)
    (hg : ∀ i j, ContDiffAt ℝ 1 (g i j) x) (hG : ∀ i j, ContDiffAt ℝ 1 (G i j) x)
    (hi : ∀ᶠ y in 𝓝 x, ∀ i j, (∑ k, g i k y * G k j y) = if i = j then 1 else 0)
    (hj : ∀ i j, (∑ k, G i k x * g k j x) = if i = j then 1 else 0)
    (i j : ι) :
    part a (g i j) x = -(∑ b, ∑ c, g i b x * part a (G b c) x * g c j x) := by
  have hline : Continuous (fun t : ℝ => x+t • a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto (fun t : ℝ => x+t • a) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using hline.tendsto 0
  have row (c : ι) : (∑ b, part a (g i b) x * G b c x) =
      -(∑ b, g i b x * part a (G b c) x) := by
    have he : (fun _ : ℝ => if i = c then (1:ℝ) else 0) =ᶠ[𝓝 0]
        (fun t => ∑ b, g i b (x+t • a) * G b c (x+t • a)) :=
      (hlim.eventually hi).mono (fun _ hy => (hy i c).symm)
    have hd : HasDerivAt (fun t : ℝ => ∑ b, g i b (x+t • a) * G b c (x+t • a))
        (∑ b, (part a (g i b) x * G b c x + g i b x * part a (G b c) x)) 0 := by
      apply HasDerivAt.fun_sum
      intro b _
      simpa only [zero_smul,add_zero] using (part_curveAt (hg i b) a).fun_mul (part_curveAt (hG b c) a)
    have hz := (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)
    rw [Finset.sum_add_distrib] at hz
    exact eq_neg_of_add_eq_zero_left hz
  calc
    _ = ∑ b, part a (g i b) x * (∑ c, G b c x * g c j x) := by simp [hj]
    _ = ∑ c, (∑ b, part a (g i b) x * G b c x) * g c j x := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [row,neg_mul,Finset.sum_mul,Finset.sum_neg_distrib]
      rw [Finset.sum_comm]

private theorem rotate_sum (F : ι → ι → ι → ℝ) :
    (∑ i, ∑ b, ∑ c, F i b c) = ∑ c, ∑ i, ∑ b, F i b c := by
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem contracted_gamma (g : ι → ι → ℝ) (D : ι → ι → ι → ℝ)
    (hs : ∀ i j, g i j = g j i) (j : ι) :
    (∑ i, ∑ b, g i b * ∑ c, g j c * ((D i b c + D b i c - D c i b) / 2)) =
      (∑ i, ∑ b, ∑ c, g i b * D i b c * g c j) -
      (∑ c, (∑ i, ∑ b, g i b * D c i b) * g c j) / 2 := by
  let A (i b c : ι) := g i b * D i b c * g c j
  let T (i b c : ι) := g i b * D c i b * g c j
  have he (i b c : ι) :
      g i b * (g j c * ((D i b c + D b i c - D c i b) / 2)) =
      (A i b c + A b i c - T i b c)/2 := by
    unfold A T
    rw [hs j c,hs b i]
    ring
  have hA : (∑ i, ∑ b, ∑ c, A b i c) = ∑ i, ∑ b, ∑ c, A i b c := by
    rw [Finset.sum_comm]
  simp only [Finset.mul_sum,he,← Finset.sum_div,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [hA,rotate_sum T]
  unfold A T
  simp only [Finset.sum_mul]
  ring

namespace LocalData
variable (d : LocalData ι E) {y : E} {ρ : E → ℝ}

theorem inverse_swap
    (hG : ∀ᶠ z in 𝓝 y, ∀ i j, d.G i j z = d.G j i z)
    (hi : ∀ᶠ z in 𝓝 y, ∀ i j, (∑ k, d.G i k z * d.g k j z) = if i = j then 1 else 0) :
    ∀ᶠ z in 𝓝 y, ∀ i j, (∑ k, d.g i k z * d.G k j z) = if i = j then 1 else 0 := by
  filter_upwards [hG,hi] with z hs h
  intro i j
  calc
    _ = ∑ k, d.G j k z * d.g k i z := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hs k j,d.symm i k,mul_comm]
    _ = _ := by rw [h j i]; simp only [eq_comm]

theorem density_div
    (hg : ∀ i j, ContDiffAt ℝ 1 (d.g i j) y)
    (hG : ∀ i j, ContDiffAt ℝ 1 (d.G i j) y)
    (hi : ∀ᶠ z in 𝓝 y, ∀ i j, (∑ k, d.g i k z * d.G k j z) = if i = j then 1 else 0)
    (hj : ∀ i j, (∑ k, d.G i k y * d.g k j y) = if i = j then 1 else 0)
    (hρ : ContDiffAt ℝ 1 ρ y)
    (hd : ∀ i, part (d.e i) ρ y =
      (ρ y / 2) * ∑ b, ∑ c, d.g b c y * part (d.e i) (d.G b c) y) (j : Option ι) :
    (∑ i, part (d.e i) (fun z => ρ z * d.g i j z) y) =
      -ρ y * ∑ i, ∑ k, d.g i k y * d.Γ i k j y := by
  let P (i : Option ι) :=
    (∑ b, ∑ c, d.g b c y * part (d.e i) (d.G b c) y) * d.g i j y
  let T (i : Option ι) :=
    ∑ b, ∑ c, d.g i b y * part (d.e i) (d.G b c) y * d.g c j y
  have hprod (i : Option ι) :
      part (d.e i) (fun z => ρ z * d.g i j z) y = ρ y/2 * P i - ρ y * T i := by
    have hx := (part_curveAt (hρ.mul (hg i j)) (d.e i)).unique
      ((part_curveAt hρ (d.e i)).mul (part_curveAt (hg i j) (d.e i)))
    simp only [zero_smul,add_zero,hd,inverse_first_at (d.e i) hg hG hi hj i j] at hx
    rw [hx]
    unfold P T
    ring
  have hΓ : (∑ i, ∑ k, d.g i k y * d.Γ i k j y) = (∑ i, T i) - (∑ i, P i) / 2 := by
    exact contracted_gamma (fun i k => d.g i k y)
      (fun i b c => part (d.e i) (d.G b c) y) (fun i k => congrFun (d.symm i k) y) j
  rw [hΓ]
  simp only [hprod,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

end LocalData
end PLaplace.Normal
