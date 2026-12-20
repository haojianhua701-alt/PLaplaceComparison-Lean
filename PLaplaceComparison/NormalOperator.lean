module

public import PLaplaceComparison.NormalChart
public import PLaplaceComparison.NormalIdentities

@[expose] public section


/-!
# The p-Bochner identities at a regular point

The operator is evaluated by taking derivatives along the coordinate
axes and summing them at the base point, where the Christoffel symbols
vanish. The function differentiated in the pairing is the coordinate
p-Laplacian, written using the ordinary Laplacian and the gradient of w.
-/

namespace PLaplace.Normal.Chart
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] (d : Chart ι)

def component (p l : ℝ) (i : Option ι) (t : ℝ) :=
  d.w i t ^ (p/2-1) * d.raise (d.partialPower l) i i t +
    (p-2) * d.w i t ^ (p/2-2) *
      (d.raise d.v i i t * ∑ j, d.raise d.v i j t * d.partialPower l i j t)

def operator (p l : ℝ) := ∑ i, deriv (d.component p l i) 0

def deltaP (p t : ℝ) :=
  d.w none t ^ (p/2-1) *
    laplacian (d.g none) (christoffel (d.g none) d.A) (d.v none) d.u t +
    (p-2) * d.w none t ^ (p/2-2) *
      ((∑ j, d.raise d.v none j t * d.partialPower 1 none j t) / 2)

theorem operator_eq (p l : ℝ) : d.operator p l = L p l d.c d.H d.T d.B := by
  unfold operator L linearized
  apply Finset.sum_congr rfl
  intro i _
  have hw := (d.w_data i).1
  have hpos : 0 < d.w i 0 := by rw [hw]; exact sq_pos_of_pos d.hc
  obtain ⟨ha,da⟩ := d.raised (d.partial_deriv l i) i
  obtain ⟨hb,db⟩ := linearized_product (H := d.H) (R := d.R l) i
    (fun j => (d.velocity i j).1) (fun j => (d.velocity i j).2)
    (d.partial_value l i) (d.partial_deriv l i)
  have h := (fluxD_correct p hpos (d.w_data i).2.1 da db).deriv
  rw [hw,ha,d.partial_value,hb] at h
  unfold component
  simpa only [R, ite_true] using h

theorem pairing_eq (p : ℝ) :
    d.c * deriv (d.deltaP p) 0 = pairing p d.c d.H d.T d.B := by
  have hw := (d.w_data none).1
  have hpos : 0 < d.w none 0 := by rw [hw]; exact sq_pos_of_pos d.hc
  obtain ⟨ha,da⟩ := laplacian_of_metric (T := d.T) (B := d.B)
    (d.hg none) (d.dg none) d.hu d.du (d.hv none)
    (fun k => (d.dv none k).differentiableAt) d.hA d.dA
  have hwj (j : Option ι) : d.partialPower 1 none j 0 = 2*d.c*d.H none j := by
    simp [d.partial_value,Z]
  obtain ⟨hb,db⟩ := gradient_pair (H := d.H)
    (fun j => (d.velocity none j).1) (fun j => (d.velocity none j).2)
    hwj (d.partial_deriv 1 none)
  have h := (fluxD_correct p hpos (d.w_data none).2.1 da db).deriv
  rw [hw,ha,hb] at h
  unfold pairing deltaP
  apply congrArg (fun x => d.c * x)
  simpa only [R,ite_true,X,sub_self,Real.rpow_zero,one_mul,zero_mul,add_zero,deltaP] using h

/-- All three identities at one regular point, expressed by ordinary
directional derivatives. No derivative of the flux or of w is an input. -/
theorem lemma_2_1 (p : ℝ) (hp : 1 < p) :
    d.operator p 1 / 2 =
      (d.w none 0)^(p/2-1)*(Bochner.energy d.H+d.c^2*ric00 d.B) +
      (p-2)/4*(d.w none 0)^(p/2-2)*(∑ i, (deriv (d.w i) 0)^2) +
        d.c*deriv (d.deltaP p) 0 ∧
    d.operator p (p/2) / p =
      (d.w none 0)^(p-2)*(weightedEnergy p d.H+d.c^2*ric00 d.B) +
      (d.w none 0)^(p/2-1)*(d.c*deriv (d.deltaP p) 0) ∧
    ∀ l : ℝ, 0 < l → d.operator p l / (2*l*(d.w none 0)^(l+p/2-2)) =
      (p-1)*(2*l-1)*d.H none none^2 + (2*l+p-2)*(∑ i : ι, d.H none (some i)^2) +
      Bochner.energy (fun i j : ι => d.H (some i) (some j)) + d.c^2*ric00 d.B +
      (d.w none 0)^(1-p/2)*(d.c*deriv (d.deltaP p) 0) := by
  have dw (i : Option ι) := (d.w_data i).2.1.deriv
  simp only [d.operator_eq,d.pairing_eq,(d.w_data none).1,dw]
  exact lemma_2_1_coordinates p d.c d.H d.T d.B hp d.hc d.hH d.ht d.hB d.hs

end
end PLaplace.Normal.Chart
