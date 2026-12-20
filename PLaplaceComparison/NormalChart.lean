module

public import PLaplaceComparison.NormalBochner
public import PLaplaceComparison.NormalProduct
public import PLaplaceComparison.NormalLaplacian

@[expose] public section


/-!
# Coordinate restrictions at a regular point

Take axes with v_0=c>0, where 0 is represented by none. Along axis i
write g i for the inverse metric and v i for the coordinate partials.
Only along axis 0 are the covariant metric derivatives A and the second
partials u needed. The arrays record ordinary partial derivatives. They
satisfy the symmetries of the Taylor coefficients of a scalar and a metric.

Only diagonal second partials of a test function occur in the divergence
at this point. To keep the other derivatives arbitrary, the component of
d(w^l) along j restricted to axis i ≠ j has a free differentiable increment
off(l,i,j,t) - off(l,i,j,0). This parametrizes all such restrictions.
-/
namespace PLaplace.Normal
open Filter Topology
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι]

structure Chart (ι : Type*) where
  c : ℝ
  H : Option ι → Option ι → ℝ
  T : Option ι → Option ι → Option ι → ℝ
  B : Option ι → Option ι → Option ι → Option ι → ℝ
  g : Option ι → Option ι → Option ι → ℝ → ℝ
  v : Option ι → Option ι → ℝ → ℝ
  u : Option ι → Option ι → ℝ → ℝ
  A : Option ι → Option ι → Option ι → ℝ → ℝ
  off : ℝ → Option ι → Option ι → ℝ → ℝ
  hc : 0 < c
  hH : ∀ i j, H i j = H j i
  ht : ∀ i, T i i none = T none i i
  hB : ∀ a b i j, B a b i j = B b a i j
  hs : ∀ a b i j, B a b i j = B a b j i
  reg : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), (∀ j k, DifferentiableAt ℝ (g i j k) t) ∧
    (∀ j, DifferentiableAt ℝ (v i j) t)
  hg : ∀ i j k, g i j k 0 = if j = k then 1 else 0
  dg : ∀ i j k, HasDerivAt (g i j k) 0 0
  ddg : ∀ i j k, HasDerivAt (deriv (g i j k)) (B i i j k) 0
  hv : ∀ i j, v i j 0 = if j = none then c else 0
  dv : ∀ i j, HasDerivAt (v i j) (H i j) 0
  ddv : ∀ i j, HasDerivAt (deriv (v i j)) (T i i j) 0
  hu : ∀ i j, u i j 0 = H i j
  du : ∀ i j, HasDerivAt (u i j) (T none i j) 0
  hA : ∀ i j k, A i j k 0 = 0
  dA : ∀ i j k, HasDerivAt (A i j k) (-B none i j k) 0
  doff : ∀ l i j, DifferentiableAt ℝ (off l i j) 0

namespace Chart
variable (d : Chart ι)

noncomputable def w (i : Option ι) := gradientSq (d.g i) (d.v i)
noncomputable def power (l : ℝ) (i : Option ι) := fun t => d.w i t ^ l

noncomputable def partialPower (l : ℝ) (i j : Option ι) (t : ℝ) :=
  if i = j then deriv (d.power l i) t
  else deriv (d.power l j) 0 + (d.off l i j t - d.off l i j 0)

noncomputable def raise (P : Option ι → Option ι → ℝ → ℝ) (i j : Option ι) (t : ℝ) :=
  ∑ k, d.g i j k t * P i k t

theorem w_data (i : Option ι) :
    d.w i 0 = d.c^2 ∧ HasDerivAt (d.w i) (2*d.c*d.H none i) 0 ∧
    HasDerivAt (deriv (d.w i)) (w2 d.c d.H d.T d.B i) 0 := by
  rw [d.hH none i]
  exact gradientSq_derivatives (d.reg i) (d.hg i) (d.dg i) (d.ddg i)
    (d.hv i) (d.dv i) (d.ddv i)

theorem power_data (l : ℝ) (i : Option ι) :
    HasDerivAt (d.power l i) (Z l d.c d.H i) 0 ∧
    HasDerivAt (deriv (d.power l i)) (X l d.c d.H d.T d.B i) 0 := by
  unfold Z X
  rw [d.hH none i]
  exact gradientSq_power (d.reg i) (d.hg i) (d.dg i) (d.ddg i)
    (d.hv i) (d.dv i) (d.ddv i) d.hc.ne' l

theorem partial_value (l : ℝ) (i j : Option ι) :
    d.partialPower l i j 0 = Z l d.c d.H j := by
  by_cases e : i = j
  · subst i
    simp [partialPower,(d.power_data l j).1.deriv]
  simp [partialPower,e,(d.power_data l j).1.deriv]

noncomputable def R (l : ℝ) (i j : Option ι) :=
  if i = j then X l d.c d.H d.T d.B i else deriv (d.off l i j) 0

theorem partial_deriv (l : ℝ) (i j : Option ι) :
    HasDerivAt (d.partialPower l i j) (d.R l i j) 0 := by
  unfold partialPower
  by_cases e : i = j
  · simpa only [partialPower,R,ite_eq_left e] using (d.power_data l i).2
  simp only [R,ite_eq_right e]
  exact ((d.doff l i j).hasDerivAt.sub_const (d.off l i j 0)).const_add (deriv (d.power l j) 0)

theorem raised {P : Option ι → Option ι → ℝ → ℝ} {i : Option ι}
    {D : Option ι → ℝ} (hd : ∀ k, HasDerivAt (P i k) (D k) 0) (j : Option ι) :
    d.raise P i j 0 = P i j 0 ∧ HasDerivAt (d.raise P i j) (D j) 0 := by
  constructor
  · simp [raise,d.hg,ite_mul]
  have h : HasDerivAt (d.raise P i j) (∑ k, d.g i j k 0 * D k) 0 := by
    unfold raise
    apply HasDerivAt.fun_sum
    intro k _
    simpa only [zero_mul,zero_add] using! (d.dg i j k).mul (hd k)
  simpa only [d.hg,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using h

theorem velocity (i j : Option ι) :
    d.raise d.v i j 0 = along j d.c ∧ HasDerivAt (d.raise d.v i j) (d.H i j) 0 := by
  obtain ⟨h,h'⟩ := d.raised (d.dv i) j
  refine ⟨?_,h'⟩
  rw [h,d.hv]
  cases j <;> simp [along]

end Chart
end
end PLaplace.Normal
