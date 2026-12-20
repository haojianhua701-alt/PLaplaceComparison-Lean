module

public import PLaplaceComparison.OrdinaryDivergence

@[expose] public section


/-! # Divergence form of the coordinate p-Laplacian on the regular locus -/
namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)

variable {y : E} {ρ v : E → ℝ}

noncomputable def weightedFlux (p : ℝ) (ρ v : E → ℝ) (i : Option ι) (z : E) :=
  (d.Q v z)^(p/2-1) * d.raisedFlux ρ v i z

theorem flux_reg (p : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 1 (d.g i j) y)
    (hρ : ContDiffAt ℝ 1 ρ y) (hv : ContDiffAt ℝ 2 v y)
    (hw : 0 < d.Q v y) (i : Option ι) :
    ContDiffAt ℝ 1 (d.weightedFlux p ρ v i) y :=
  ((d.q_reg hg hv).rpow_const_of_ne hw.ne').mul (d.raisedFlux_reg hg hρ hv i)

theorem p_div (p : ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 1 (d.g i j) y)
    (hG : ∀ i j, ContDiffAt ℝ 1 (d.G i j) y)
    (hi : ∀ᶠ z in 𝓝 y, ∀ i j, (∑ k, d.g i k z * d.G k j z) = if i = j then 1 else 0)
    (hj : ∀ i j, (∑ k, d.G i k y * d.g k j y) = if i = j then 1 else 0)
    (hρ : ContDiffAt ℝ 1 ρ y)
    (hd : ∀ i, part (d.e i) ρ y = ρ y / 2 * ∑ b, ∑ c, d.g b c y * part (d.e i) (d.G b c) y)
    (hv : ContDiffAt ℝ 2 v y) (hw : 0 < d.Q v y) :
    (∑ i, part (d.e i) (d.weightedFlux p ρ v i) y) = ρ y * d.pOp p v y := by
  have de (i : Option ι) :
      part (d.e i) (d.weightedFlux p ρ v i) y =
      (p/2-1)*d.Q v y^(p/2-2)*(d.raisedFlux ρ v i y * part (d.e i) (d.Q v) y) +
      d.Q v y^(p/2-1)*part (d.e i) (d.raisedFlux ρ v i) y := by
    have hq := part_curveAt (d.q_reg hg hv) (d.e i)
    have hh := (hq.rpow_const (p:=p/2-1) (Or.inl (by simpa using hw.ne'))).mul
      (part_curveAt (d.raisedFlux_reg hg hρ hv i) (d.e i))
    have e := (part_curveAt (d.flux_reg p hg hρ hv hw i) (d.e i)).unique hh
    rw [e]
    simp only [zero_smul,add_zero,show p/2-1-1=p/2-2 by ring]
    ring
  have hq : (∑ i, d.raisedFlux ρ v i y * part (d.e i) (d.Q v) y) = ρ y * d.drift v y := by
    unfold drift raisedFlux
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  simp only [de,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [hq,d.ordinary_div hg hG hi hj hρ hd hv,pOp]
  ring

end
end PLaplace.Normal.LocalData
