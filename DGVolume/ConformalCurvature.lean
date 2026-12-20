module

public import ConformalConnection

@[expose] public section
noncomputable section
namespace PLaplace.Normal.LocalData
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype ι] in
private theorem shift_trace (s : Option ι → ℝ) (i k : Option ι) :
    shift s k i k = s i := by
  by_cases he : i = k
  · subst k
    simp [shift]
  simp [shift,he,Ne.symm he]

private theorem shift_one (s : Option ι → ℝ) (i : Option ι) :
    ∑ l, shift s i i l * s l = 2*s i^2 - ∑ l, s l ^ 2 := by
  have h (l : Option ι) : shift s i i l * s l =
      (if i = l then 2*s i^2 else 0) - s l ^2 := by
    by_cases he : i = l
    · subst l; simp [shift]; ring
    simp [shift,he]; ring
  simp_rw [h]
  simp [Finset.sum_sub_distrib]

private theorem shift_two (s : Option ι → ℝ) (i k : Option ι) :
    ∑ l, shift s k i l * shift s i l k =
      (s i^2 - s k^2) + (if i = k then 2*s i^2 - ∑ l, s l ^ 2 else 0) := by
  by_cases he : i = k
  · subst k
    simp_rw [shift_trace s _ i]
    rw [shift_one, sub_self, zero_add,ite_true]
  have h (l : Option ι) : shift s k i l * shift s i l k =
      (if k = l then s i^2 else 0) - (if i = l then s k^2 else 0) := by
    by_cases h₁ : i = l
    · subst l; simp [shift,he,Ne.symm he,sq]
    by_cases h₂ : k = l
    · subst l; simp [shift,he,Ne.symm he,sq]
    simp [shift,h₁,h₂,Ne.symm h₂,he,Ne.symm he]
  simp_rw [h]
  simp [Finset.sum_sub_distrib,he]

private theorem shift_contraction (s : Option ι → ℝ) (i : Option ι) :
    ∑ k, ∑ l, (shift s i i l * shift s k l k - shift s k i l * shift s i l k) =
      ((Fintype.card (Option ι) : ℝ)-2) * (s i^2 - ∑ l, s l ^ 2) := by
  simp_rw [Finset.sum_sub_distrib,shift_trace,shift_one,shift_two]
  simp [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

private theorem shift_linear (s : Option ι → Option ι → ℝ) (i : Option ι) :
    ∑ k, (shift (s k) i i k - shift (s i) k i k) =
      -((Fintype.card (Option ι) : ℝ)-2) * s i i - ∑ l, s l l := by
  have h (k : Option ι) : shift (s k) i i k - shift (s i) k i k =
      (if i = k then 2*s i i else 0) - s k k - s i i := by
    rw [shift_trace]
    by_cases he : i = k
    · subst k; simp [shift]; ring
    simp [shift,he]
  simp_rw [h]
  simp [Finset.sum_sub_distrib]
  ring

variable (d : LocalData ι E) {u : E → ℝ}

def rescaledRicci (u : E → ℝ) (i j : Option ι) (y : E) : ℝ :=
  ∑ k, (part (d.e k) (d.rescaledChristoffel u i j k) y -
    part (d.e i) (d.rescaledChristoffel u k j k) y +
    ∑ l, (d.rescaledChristoffel u i j l y * d.rescaledChristoffel u k l k y -
      d.rescaledChristoffel u k j l y * d.rescaledChristoffel u i l k y))

/-- Transformation of every diagonal entry in an adapted orthonormal frame. -/
theorem rescaledRicci_diagonal (hu : ContDiffAt ℝ 2 u d.x) (i : Option ι) :
    d.rescaledRicci u i i d.x =
      d.coordinateRicci i i d.x -
      ((Fintype.card (Option ι) : ℝ)-2) *
        (part (d.e i) (part (d.e i) u) d.x - (part (d.e i) u d.x)^2) -
      ((∑ k, part (d.e k) (part (d.e k) u) d.x) +
        ((Fintype.card (Option ι) : ℝ)-2) * ∑ k, (part (d.e k) u d.x)^2) := by
  let s := fun k => part (d.e k) u d.x
  let H := fun k l => part (d.e k) (part (d.e l) u) d.x
  have h₁ := shift_linear H i
  have h₂ := shift_contraction s i
  unfold H at h₁
  unfold s at h₂
  unfold rescaledRicci coordinateRicci
  simp only [d.christoffel_zero,zero_mul,sub_zero,Finset.sum_const_zero,add_zero,
    d.part_connection hu,d.connection_value hu,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_sub_distrib] at h₁ h₂
  linear_combination h₁ + h₂

def scalarAt : ℝ :=
  ∑ i, ∑ j, d.g i j d.x * d.coordinateRicci i j d.x

def rescaledScalarAt (u : E → ℝ) : ℝ :=
  ∑ i, ∑ j, d.rescaledInv u i j d.x * d.rescaledRicci u i j d.x

/-- Taking the full inverse-metric trace recovers the scalar curvature law. -/
theorem rescaled_scalar (hu : ContDiffAt ℝ 2 u d.x) :
    Real.exp (2*u d.x) * d.rescaledScalarAt u =
      d.scalarAt - 2*((Fintype.card (Option ι) : ℝ)-1) *
        (∑ k, part (d.e k) (part (d.e k) u) d.x) -
      ((Fintype.card (Option ι) : ℝ)-1) * ((Fintype.card (Option ι) : ℝ)-2) *
        ∑ k, (part (d.e k) u d.x)^2 := by
  have h₁ : Real.exp (2*u d.x) * d.rescaledScalarAt u = ∑ i, d.rescaledRicci u i i d.x := by
    unfold rescaledScalarAt
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    simp [rescaledInv,d.hg0,ite_mul,mul_ite,← mul_assoc,← Real.exp_add]
  have h₂ : d.scalarAt = ∑ i, d.coordinateRicci i i d.x := by
    simp [scalarAt,d.hg0,ite_mul]
  rw [h₁,h₂]
  simp_rw [d.rescaledRicci_diagonal hu]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
  ring

end PLaplace.Normal.LocalData
end

noncomputable section
namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (d : LocalData ι E) {u : E → ℝ} {ω : ℝ → ℝ}

def schoutenNormal (p : ℝ) : ℝ :=
  let n : ℝ := Fintype.card (Option ι)
  ((p-2)*d.coordinateRicci none none d.x +
    (n-p)/(2*(n-1))*d.scalarAt*d.G none none d.x)/(n-2)

/-- The original first frame vector is rescaled by exp(-u) in both slots. -/
def rescaledNormal (p : ℝ) (u : E → ℝ) : ℝ :=
  let n : ℝ := Fintype.card (Option ι)
  Real.exp (-(u d.x)) ^ 2 *
    (((p-2)*d.rescaledRicci u none none d.x +
      (n-p)/(2*(n-1))*d.rescaledScalarAt u*d.rescaled u none none d.x)/(n-2))

theorem normal_change (hn : 2 < (Fintype.card (Option ι) : ℝ))
    (hu : ContDiffAt ℝ 2 u d.x) (p : ℝ) :
    Real.exp (2 * u d.x) * d.rescaledNormal p u - d.schoutenNormal p =
      -(p-2) * part (d.e none) (part (d.e none) u) d.x -
      (∑ k, part (d.e k) (part (d.e k) u) d.x) +
      (p-2) * (part (d.e none) u d.x)^2 -
      ((Fintype.card (Option ι) : ℝ)+p-4)/2 * ∑ k, (part (d.e k) u d.x)^2 := by
  have hn' : 1 < (Fintype.card (Option ι) : ℝ) := one_lt_two.trans hn
  have he : Real.exp (2*u d.x) * Real.exp (-(u d.x)) ^ 2 = 1 := by
    rw [sq,← Real.exp_add,← Real.exp_add,show 2*u d.x + (-u d.x + -u d.x) = 0 by ring,Real.exp_zero]
  have hs : d.rescaledScalarAt u * d.rescaled u none none d.x =
      d.scalarAt - 2*((Fintype.card (Option ι) : ℝ)-1) *
        (∑ k, part (d.e k) (part (d.e k) u) d.x) -
      ((Fintype.card (Option ι) : ℝ)-1) * ((Fintype.card (Option ι) : ℝ)-2) *
        ∑ k, (part (d.e k) u d.x)^2 := by
    rw [rescaled,d.hG0,ite_eq_left rfl,mul_one,mul_comm]
    exact d.rescaled_scalar hu
  dsimp only [rescaledNormal,schoutenNormal]
  rw [← mul_assoc,he,one_mul,d.rescaledRicci_diagonal hu,mul_assoc _ (d.rescaledScalarAt u),
    hs,d.hG0,ite_eq_left rfl,mul_one]
  field_simp [(sub_pos.mpr hn).ne',(sub_pos.mpr hn').ne']
  ring

theorem conformal_first {y : E} (hv : ContDiffAt ℝ 2 d.V y)
    (hω : ContDiffAt ℝ 2 ω (d.V y)) (i : Option ι) :
    part (d.e i) (ω ∘ d.V) y = deriv ω (d.V y) * part (d.e i) d.V y := by
  have hd := ((hω.differentiableAt (by norm_num)).hasDerivAt).comp_of_eq 0
    (part_curveAt (hv.of_le (by norm_num)) (d.e i)) (by simp)
  exact (part_curveAt ((hω.comp y hv).of_le (by norm_num)) (d.e i)).unique hd

theorem conformal_second (hω : ContDiffAt ℝ 2 ω (d.V d.x)) (i : Option ι) :
    part (d.e i) (part (d.e i) (ω ∘ d.V)) d.x =
      deriv (deriv ω) (d.V d.x) * (part (d.e i) d.V d.x)^2 +
      deriv ω (d.V d.x) * d.chart.H i i := by
  have he : part (d.e i) (ω ∘ d.V) =ᶠ[𝓝 d.x]
      fun y => deriv ω (d.V y) * part (d.e i) d.V y := by
    filter_upwards [d.smooth_V.eventually (by simp),
      d.hv.continuousAt.eventually (hω.eventually (by simp))] with y hy hy'
    exact d.conformal_first hy hy' i
  have hc : ContDiffAt ℝ 1 (deriv ω) (d.V d.x) := part_regularAt (n:=1) hω 1
  have hd := ((hc.differentiableAt (by norm_num)).hasDerivAt).comp_of_eq 0
    (part_curveAt (d.hv.of_le (by norm_num)) (d.e i)) (by simp)
  have hm := hd.mul (part_curveAt ((d.dv_reg i).of_le (by norm_num)) (d.e i))
  have hu := part_regularAt (n:=1) (hω.comp d.x d.smooth_V) (d.e i)
  have hh := part_curveAt (hu.congr_of_eventuallyEq he.symm) (d.e i)
  have eq := hh.unique hm
  simp only [Function.comp_apply,zero_smul,add_zero] at eq
  rw [show part (d.e i) (part (d.e i) (ω ∘ d.V)) d.x =
    part (d.e i) (fun y => deriv ω (d.V y) * part (d.e i) d.V y) d.x by
      unfold part at *; rw [he.fderiv_eq],eq,sq,← mul_assoc]
  rfl

end PLaplace.Normal.LocalData
end
