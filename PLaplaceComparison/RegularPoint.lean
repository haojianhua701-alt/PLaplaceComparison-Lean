module

public import PLaplaceComparison.NormalData

@[expose] public section


/-!
# Lemma 2.1 for a smooth function in adapted normal coordinates

Every derivative on the left of the identities is a derivative of a
coordinate flux. The derivative of the p-Laplacian on the right is taken
along the gradient axis. In the notation below W is the squared length
of the gradient, and P evaluates actual partial derivatives of W^l.
-/
namespace PLaplace.Normal.LocalData
open Filter Topology
open scoped Classical
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (d : LocalData ι E)

def P (l : ℝ) (i j : Option ι) (t : ℝ) :=
  part (d.e j) (fun y => d.W y ^ l) (d.x + t • d.e i)

theorem power_along (l : ℝ) (i : Option ι) :
    deriv (d.chart.power l i) =ᶠ[𝓝 (0:ℝ)] d.P l i i := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => d.x + s • d.e i) (d.e i) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (d.e i)).const_add d.x
  have hlim : Tendsto (fun s : ℝ => d.x + s • d.e i) (𝓝 0) (𝓝 d.x) := by
    simpa only [zero_smul,add_zero] using (hline 0).continuousAt.tendsto
  filter_upwards [hlim.eventually ((d.power_reg l).eventually (by simp))] with t ht
  exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv

theorem partial_eq (l : ℝ) (i : Option ι) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, d.chart.partialPower l i j t = d.P l i j t := by
  apply eventually_all.mpr
  intro j
  by_cases he : i = j
  · subst j
    simpa only [Chart.partialPower,ite_true] using (d.power_along l i).eventually
  have h0 : deriv (d.chart.power l j) 0 = d.P l i j 0 := by
    rw [(d.power_along l j).eq_of_nhds]
    simp only [P,zero_smul,add_zero]
  exact Eventually.of_forall (fun t => by
    rw [Chart.partialPower,ite_eq_right he,h0]
    change d.P l i j 0 + (d.P l i j t - d.P l i j 0) = _
    ring)

def linearFlux (p l : ℝ) (i : Option ι) (t : ℝ) :=
  d.W (d.x+t • d.e i) ^ (p/2-1) * d.chart.raise (d.P l) i i t +
    (p-2) * d.W (d.x+t • d.e i) ^ (p/2-2) *
      (d.chart.raise d.chart.v i i t * ∑ j, d.chart.raise d.chart.v i j t * d.P l i j t)

def Lp (p l : ℝ) := ∑ i, deriv (d.linearFlux p l i) 0

def pLaplacian (p t : ℝ) :=
  d.W (d.x+t • d.e none) ^ (p/2-1) *
    laplacian (d.chart.g none) (christoffel (d.chart.g none) d.chart.A)
      (d.chart.v none) d.chart.u t +
  (p-2) * d.W (d.x+t • d.e none) ^ (p/2-2) *
    ((∑ j, d.chart.raise d.chart.v none j t * d.P 1 none j t) / 2)

theorem Lp_eq (p l : ℝ) : d.Lp p l = d.chart.operator p l := by
  unfold Lp Chart.operator
  apply Finset.sum_congr rfl
  intro i _
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [d.partial_eq l i] with t ht
  unfold linearFlux Chart.component Chart.raise
  simp only [ht]
  rfl

theorem delta_eq (p : ℝ) :
    deriv (d.pLaplacian p) 0 = deriv (d.chart.deltaP p) 0 := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [d.partial_eq 1 none] with t ht
  unfold pLaplacian Chart.deltaP
  simp only [ht]
  rfl

theorem lemma_2_1 (p : ℝ) (hp : 1 < p) :
    d.Lp p 1 / 2 =
      (d.W d.x)^(p/2-1)*(Bochner.energy d.chart.H+d.c^2*ric00 d.chart.B) +
      (p-2)/4*(d.W d.x)^(p/2-2)*(∑ i, (part (d.e i) d.W d.x)^2) +
        d.c*deriv (d.pLaplacian p) 0 ∧
    d.Lp p (p/2) / p =
      (d.W d.x)^(p-2)*(weightedEnergy p d.chart.H+d.c^2*ric00 d.chart.B) +
      (d.W d.x)^(p/2-1)*(d.c*deriv (d.pLaplacian p) 0) ∧
    ∀ l : ℝ, 0 < l → d.Lp p l / (2*l*(d.W d.x)^(l+p/2-2)) =
      (p-1)*(2*l-1)*d.chart.H none none^2 +
      (2*l+p-2)*(∑ i : ι, d.chart.H none (some i)^2) +
      Bochner.energy (fun i j : ι => d.chart.H (some i) (some j)) + d.c^2*ric00 d.chart.B +
      (d.W d.x)^(1-p/2)*(d.c*deriv (d.pLaplacian p) 0) := by
  have hw : d.chart.w none 0 = d.W d.x := by
    change d.W (d.x + (0:ℝ) • d.e none) = _
    rw [zero_smul,add_zero]
  have hder (i : Option ι) : deriv (d.chart.w i) 0 = part (d.e i) d.W d.x := by
    have h : ContDiffAt ℝ 2 d.W d.x := by simpa using (d.power_reg 1)
    exact (part_curveAt (h.of_le (by norm_num)) (d.e i)).deriv
  have h := d.chart.lemma_2_1 p hp
  simp only [hw,hder] at h
  simp only [d.Lp_eq,d.delta_eq]
  exact h

end
end PLaplace.Normal.LocalData
