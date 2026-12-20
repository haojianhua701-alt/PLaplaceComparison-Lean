module

public import PLaplaceComparison.RegularPoint

@[expose] public section


/-!
# The normal second derivative and the tangential trace

Evaluate the p-Laplacian on the gradient axis at a regular point
and separate the Hessian trace on the tangent space of the level set.
-/
namespace PLaplace.Normal
open Filter Topology
open scoped Classical

private theorem axis_value {ι : Type*} [Fintype ι] (d : Chart ι) (p : ℝ) :
    d.deltaP p 0 = (d.w none 0)^(p/2-1) *
      (Bochner.tr d.H + (p-2)*d.H none none) := by
  obtain ⟨ha,_⟩ := laplacian_of_metric (T := d.T) (B := d.B)
    (d.hg none) (d.dg none) d.hu d.du (d.hv none)
    (fun k => (d.dv none k).differentiableAt) d.hA d.dA
  have hwj (j : Option ι) : d.partialPower 1 none j 0 = 2*d.c*d.H none j := by
    simp [d.partial_value,Z]
  obtain ⟨hb,_⟩ := gradient_pair (H := d.H)
    (fun j => (d.velocity none j).1) (fun j => (d.velocity none j).2)
    hwj (d.partial_deriv 1 none)
  have hw : 0 < d.c^2 := sq_pos_of_pos d.hc
  have hex : (d.c^2)^(p/2-2)*d.c^2 = (d.c^2)^(p/2-1) := by
    rw [← Real.rpow_add_one hw.ne', show p/2-2+1 = p/2-1 by ring]
  rw [Chart.deltaP,ha,hb,(d.w_data none).1,← hex]
  ring

namespace LocalData
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem part_W (d : LocalData ι E) (i : Option ι) :
    part (d.e i) d.W d.x = 2*d.c*d.chart.H none i := by
  have h : ContDiffAt ℝ 2 d.W d.x := by simpa using (d.power_reg 1)
  have hv := part_curveAt (h.of_le (by norm_num)) (d.e i)
  exact hv.unique (d.chart.w_data i).2.1

theorem hasDeriv_W (d : LocalData ι E) :
    HasDerivAt (fun t : ℝ => d.W (d.x+t • d.e none)) (2*d.c*d.chart.H none none) 0 :=
  (d.chart.w_data none).2.1

theorem axis_op (d : LocalData ι E) (p : ℝ) :
    d.pLaplacian p 0 = (d.W d.x)^(p/2-1) *
      (Bochner.tr d.chart.H + (p-2)*d.chart.H none none) := by
  have he : d.pLaplacian p 0 = d.chart.deltaP p 0 := by
    have h := (d.partial_eq 1 none).self_of_nhds
    unfold pLaplacian Chart.deltaP
    simp only [h]
    rfl
  have hw : d.chart.w none 0 = d.W d.x := by
    change d.W (d.x + (0:ℝ) • d.e none) = _
    rw [zero_smul,add_zero]
  rw [he,axis_value,hw]

theorem tangential_trace (d : LocalData ι E) (p h B : ℝ)
    (he : d.pLaplacian p 0 = h*(d.W d.x)^(p/2)+B*(1-(d.W d.x)^(p/2))) :
    Bochner.tr (fun i j : ι => d.chart.H (some i) (some j)) =
      h*d.W d.x+B*((d.W d.x)^(1-p/2)-d.W d.x)-(p-1)*d.chart.H none none := by
  have hw : 0 < d.W d.x := by rw [d.W_value]; exact sq_pos_of_pos d.hc
  have h0 : (d.W d.x)^(1-p/2) * (d.W d.x)^(p/2-1) = 1 := by
    rw [← Real.rpow_add hw,show 1-p/2+(p/2-1) = 0 by ring,Real.rpow_zero]
  have h1 : (d.W d.x)^(1-p/2) * (d.W d.x)^(p/2) = d.W d.x := by
    rw [← Real.rpow_add hw,sub_add_cancel,Real.rpow_one]
  have hh : Bochner.tr d.chart.H + (p-2)*d.chart.H none none =
      h*d.W d.x+B*((d.W d.x)^(1-p/2)-d.W d.x) := by
    calc
      _ = (d.W d.x)^(1-p/2)*d.pLaplacian p 0 := by
        rw [d.axis_op,← mul_assoc,h0,one_mul]
      _ = _ := by
        rw [he]
        calc
          _ = h*((d.W d.x)^(1-p/2)*(d.W d.x)^(p/2)) +
                B*((d.W d.x)^(1-p/2)-(d.W d.x)^(1-p/2)*(d.W d.x)^(p/2)) := by ring
          _ = _ := by rw [h1]
  unfold Bochner.tr at hh ⊢
  rw [Fintype.sum_option] at hh
  linarith only [hh]

end LocalData
end PLaplace.Normal
