module
public import Mathlib.Analysis.Calculus.Deriv.Pow

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Differentiating the squared gradient in a normal frame

Restrict the inverse metric and the first coordinate derivatives of a
function to a coordinate line through the point. At the origin the
distinguished coordinate is the gradient direction. The calculation
retains the second derivatives of the inverse metric explicitly.
-/

namespace PLaplace.Normal

open Filter Topology
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

noncomputable def gradientSq (g : Option ι → Option ι → ℝ → ℝ) (v : Option ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k, ∑ l, g k l t * v k t * v l t

private def first (G u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv G t * u t + G t * deriv u t) * v t + G t * u t * deriv v t

private theorem first_deriv {G u v : ℝ → ℝ} {b x y z w : ℝ}
    (hg : HasDerivAt G 0 0) (hg' : HasDerivAt (deriv G) b 0)
    (hu : HasDerivAt u x 0) (hu' : HasDerivAt (deriv u) y 0)
    (hv : HasDerivAt v z 0) (hv' : HasDerivAt (deriv v) w 0) :
    HasDerivAt (first G u v)
      (b * u 0 * v 0 + G 0 * (y * v 0 + 2 * x * z + u 0 * w)) 0 := by
  have h := ((((hg'.mul hu).add (hg.mul hu')).mul hv)).add ((hg.mul hu).mul hv')
  apply h.congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply,hg.deriv,hu.deriv,hv.deriv]
  ring

variable {g : Option ι → Option ι → ℝ → ℝ} {v : Option ι → ℝ → ℝ}
  {B : Option ι → Option ι → ℝ} {H T : Option ι → ℝ} {c : ℝ}

private theorem gradientSq_first {t : ℝ}
    (hg : ∀ k l, DifferentiableAt ℝ (g k l) t)
    (hv : ∀ k, DifferentiableAt ℝ (v k) t) :
    HasDerivAt (gradientSq g v) (∑ k, ∑ l, first (g k l) (v k) (v l) t) t := by
  unfold gradientSq first
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.fun_sum
  intro l _
  exact ((hg k l).hasDerivAt.mul (hv k).hasDerivAt).mul (hv l).hasDerivAt

variable (hreg : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ k l, DifferentiableAt ℝ (g k l) t) ∧
    (∀ k, DifferentiableAt ℝ (v k) t))
  (hg : ∀ k l, g k l 0 = if k = l then 1 else 0)
  (hg' : ∀ k l, HasDerivAt (g k l) 0 0)
  (hg'' : ∀ k l, HasDerivAt (deriv (g k l)) (B k l) 0)
  (hv : ∀ k, v k 0 = if k = none then c else 0)
  (hv' : ∀ k, HasDerivAt (v k) (H k) 0)
  (hv'' : ∀ k, HasDerivAt (deriv (v k)) (T k) 0)

include hreg hg hg' hg'' hv hv' hv''

theorem gradientSq_derivatives :
    gradientSq g v 0 = c^2 ∧
    HasDerivAt (gradientSq g v) (2*c*H none) 0 ∧
    HasDerivAt (deriv (gradientSq g v))
      (2 * (∑ j, H j ^ 2) + 2*c*T none + c^2*B none none) 0 := by
  have diag (A : Option ι → Option ι → ℝ) :
      (∑ k, ∑ l, g k l 0 * A k l) = ∑ k, A k k := by
    simp [hg,ite_mul]
  have h0 : gradientSq g v 0 = c^2 := by
    unfold gradientSq
    simp_rw [mul_assoc]
    rw [diag (fun k l => v k 0 * v l 0)]
    simp [hv,ite_mul,mul_ite,sq]
  have h1 : HasDerivAt (gradientSq g v) (2*c*H none) 0 := by
    have hd := gradientSq_first (fun k l => (hg' k l).differentiableAt)
      (fun k => (hv' k).differentiableAt)
    have he (k l : Option ι) :
        first (g k l) (v k) (v l) 0 = g k l 0 * (H k * v l 0 + v k 0 * H l) := by
      unfold first
      rw [(hg' k l).deriv, (hv' k).deriv, (hv' l).deriv]
      ring
    convert hd using 1
    simp_rw [he]
    rw [diag (fun k l => H k * v l 0 + v k 0 * H l)]
    simp [Finset.sum_add_distrib,hv,ite_mul,mul_ite]
    ring
  refine ⟨h0,h1,?_⟩
  have h2 : HasDerivAt (fun t => ∑ k, ∑ l, first (g k l) (v k) (v l) t)
      (∑ k, ∑ l, (B k l * v k 0 * v l 0 +
        g k l 0 * (T k * v l 0 + 2 * H k * H l + v k 0 * T l))) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    apply HasDerivAt.fun_sum
    intro l _
    exact first_deriv (hg' k l) (hg'' k l) (hv' k) (hv'' k) (hv' l) (hv'' l)
  have he : deriv (gradientSq g v) =ᶠ[𝓝 (0:ℝ)]
      fun t => ∑ k, ∑ l, first (g k l) (v k) (v l) t := by
    filter_upwards [hreg] with t ht
    exact (gradientSq_first ht.1 ht.2).deriv
  convert h2.congr_of_eventuallyEq he using 1
  simp_rw [Finset.sum_add_distrib]
  rw [diag (fun k l => T k * v l 0 + 2 * H k * H l + v k 0 * T l)]
  simp [Finset.sum_add_distrib,hv,ite_mul,mul_ite,mul_assoc,← Finset.mul_sum,sq]
  ring

omit hreg hg hg' hg'' hv hv' hv'' in
/-- The second derivative power rule in one direction only needs local
differentiability of the base and a nonzero value at the point. -/
theorem power_derivatives {w : ℝ → ℝ} {a b : ℝ} (ℓ : ℝ)
    (hr : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ w t) (h0 : w 0 ≠ 0)
    (h1 : HasDerivAt w a 0) (h2 : HasDerivAt (deriv w) b 0) :
    HasDerivAt (fun t => w t ^ ℓ) (ℓ * w 0 ^ (ℓ-1) * a) 0 ∧
    HasDerivAt (deriv (fun t => w t ^ ℓ))
      (ℓ * w 0 ^ (ℓ-1) * b + ℓ * (ℓ-1) * w 0 ^ (ℓ-2) * a^2) 0 := by
  constructor
  · convert h1.rpow_const (p := ℓ) (Or.inl h0) using 1
    ring
  have he : deriv (fun t => w t ^ ℓ) =ᶠ[𝓝 (0:ℝ)]
      fun t => deriv w t * ℓ * w t ^ (ℓ-1) := by
    filter_upwards [hr,h1.continuousAt.eventually_ne h0] with t ht hn
    exact deriv_rpow_const ht (Or.inl hn)
  have hd := (h2.mul_const ℓ).mul (h1.rpow_const (p := ℓ-1) (Or.inl h0))
  convert hd.congr_of_eventuallyEq he using 1
  rw [h1.deriv, show ℓ-1-1 = ℓ-2 by ring]
  ring

theorem gradientSq_power (hc : c ≠ 0) (ℓ : ℝ) :
    HasDerivAt (fun t => gradientSq g v t ^ ℓ)
      (ℓ * (c^2) ^ (ℓ-1) * (2*c*H none)) 0 ∧
    HasDerivAt (deriv (fun t => gradientSq g v t ^ ℓ))
      (ℓ * (c^2) ^ (ℓ-1) *
        (2 * (∑ j, H j ^ 2) + 2*c*T none + c^2*B none none) +
        ℓ * (ℓ-1) * (c^2) ^ (ℓ-2) * (2*c*H none)^2) 0 := by
  obtain ⟨h0,h1,h2⟩ := gradientSq_derivatives hreg hg hg' hg'' hv hv' hv''
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (gradientSq g v) t := by
    filter_upwards [hreg] with t ht
    exact (gradientSq_first ht.1 ht.2).differentiableAt
  have hh := power_derivatives ℓ hr (by rw [h0]; exact pow_ne_zero 2 hc) h1 h2
  rw [h0] at hh
  exact hh

end
end PLaplace.Normal
