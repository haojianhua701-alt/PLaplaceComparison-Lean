module

public import DropTests
public import WeakRay

/-!
# Superlevel testing of the exponential in a linearized equation

Here D is the scaled gradient r T^(1/2) ∇Z and L represents
r² div(T∇Z). All integration by parts takes place on {σ < Z}.
We take the pointwise limit only after discarding a nonnegative
term involving the derivative of the cutoff.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Dirichlet.Drop.Superlevel
open Set Filter Topology MeasureTheory

open scoped InnerProductSpace

variable {X E V : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Z L : X → ℝ} {D : X → E} {S : Set V} {A : Space μ E V}
  {α τ σ c C a b r χ : ℝ}

def cut (α τ s : ℝ) := max (Real.exp (α*s) - Real.exp (α*τ)) 0

def dcut (α τ s : ℝ) := if τ < s then α * Real.exp (α*s) else 0

private def ramp (t τ s : ℝ) := 1 - Real.exp (-(t * (max (s-τ) 0)^2))

private def slope (t τ s : ℝ) :=
  Real.exp (-(t * (max (s-τ) 0)^2)) * (t * (2*max (s-τ) 0))

private def multiplier (t α τ s : ℝ) := ramp t τ s * (α * Real.exp (α*s))

private def dm (t α τ s : ℝ) :=
  slope t τ s * (α * Real.exp (α*s)) + α * multiplier t α τ s

private theorem ramp_deriv (t τ s : ℝ) : HasDerivAt (ramp t τ) (slope t τ s) s := by
  have h : HasDerivAt (fun v : ℝ => v-τ) 1 s := (hasDerivAt_id' s).sub_const τ
  have hp := (WeakRay.positive_square_deriv (s-τ)).comp s h
  exact (((hp.const_mul t).neg.exp).const_sub 1).congr_deriv (by
    simp only [Pi.neg_apply,Function.comp_apply,slope]; ring)

private theorem multiplier_deriv (t α τ s : ℝ) :
    HasDerivAt (multiplier t α τ) (dm t α τ s) s := by
  have h : HasDerivAt (fun v : ℝ => α*v) α s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul α
  exact ((ramp_deriv t τ s).mul (h.exp.const_mul α)).congr_deriv (by
    unfold dm multiplier
    ring)

private theorem ramp_bounds {t : ℝ} (ht : 0 ≤ t) (τ s : ℝ) :
    ramp t τ s ∈ Icc (0:ℝ) 1 ∧ 0 ≤ slope t τ s := by
  have he : Real.exp (-(t * (max (s-τ) 0)^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (sq_nonneg _)))
  refine ⟨⟨sub_nonneg.mpr he,sub_le_self _ (Real.exp_pos _).le⟩,?_⟩
  unfold slope
  exact mul_nonneg (Real.exp_pos _).le
    (mul_nonneg ht (mul_nonneg (by norm_num) (le_max_right _ _)))

private theorem ramp_zero {s : ℝ} (h : s ≤ τ) (t : ℝ) :
    ramp t τ s = 0 ∧ slope t τ s = 0 := by
  simp [ramp,slope,max_eq_right (sub_nonpos.mpr h)]

private theorem ramp_limit {s : ℝ} (h : τ < s) :
    Tendsto (fun t : ℝ => ramp t τ s) atTop (𝓝 1) := by
  have hp : 0 < (max (s-τ) 0)^2 := by rw [max_eq_left (sub_pos.mpr h).le]; exact sq_pos_of_pos (sub_pos.mpr h)
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const hp : Tendsto (fun t : ℝ => t * (max (s-τ) 0)^2) atTop atTop)
  simpa only [sub_zero,ramp,Function.comp_apply] using (tendsto_const_nhds (x := (1:ℝ))).sub ht

theorem absorb (ha : 0 < a) (hc : 0 < c) (hr : 0 < r) (C : ℝ) :
    ∃ α > 0, ∀ (g L e : ℝ), r^2*(c-C*g) ≤ L → a * (r^2*g^2) ≤ e →
      1 ≤ α * (L + α * e) := by
  let α := (1+r^2*C^2/(4*a))/(r^2*c)
  have hα : 0 < α := by unfold α; positivity
  refine ⟨α,hα,?_⟩
  intro g L e hL he
  have h1 : α * (r^2*c) = 1+r^2*C^2/(4*a) := div_mul_cancel₀ _ (by positivity)
  have h2 : r^2*C^2/(4*a) * (4*a) = r^2*C^2 := div_mul_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 4*a by positivity)
  have h3 := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4*a*α by positivity)
  have h4 := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*a*α^2 by positivity)
  have h5 := congrArg (fun t => t * (4*a)) h1
  linarith only [h2,h3,h4,h5,sq_nonneg (r*(C-2*a*α*g))]

private theorem product_ineq {s t u F : ℝ} (d v : E) (ht : 0 ≤ t) (hα : 0 < α)
    (hu : 0 ≤ u) (hF : τ < s → 1 ≤ α * (F + α * ‖d‖^2)) :
    ramp t τ s * (u * cut α τ s + ⟪v, dcut α τ s • d⟫_ℝ) ≤
      (multiplier t α τ s * u) * F +
      ⟪multiplier t α τ s • v + (dm t α τ s * u) • d, d⟫_ℝ := by
  rcases lt_or_ge τ s with hs|hs
  · have h1 := ramp_bounds ht τ s
    have htau := Real.exp_pos (α*τ)
    have h2 := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hs hα)
    have h3 := mul_le_mul_of_nonneg_left (hF hs)
      (mul_nonneg (mul_nonneg h1.1.1 hu) (Real.exp_pos (α*s)).le)
    have h4 := mul_nonneg (mul_nonneg (mul_nonneg h1.2
      (mul_nonneg hα.le (Real.exp_pos (α*s)).le)) hu) (sq_nonneg ‖d‖)
    have h5 := mul_nonneg (mul_nonneg h1.1.1 hu) htau.le
    rw [cut,max_eq_left (sub_pos.mpr h2).le,dcut,ite_eq_left hs,real_inner_smul_right,
      inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    unfold dm multiplier
    linarith only [h3,h4,h5]
  obtain ⟨h1,h2⟩ := ramp_zero hs t
  simp [dm,multiplier,h1,h2]

/-- Smooth compactly supported tests on the regular open set are closed
under C¹ multipliers in Z. The identity is Green's formula for these
tests. The truncation rule is the ordinary local H¹ chain rule for a
positive part supported away from the lower threshold. -/
structure Patch [TopologicalSpace X] (A : Space μ E V) (S : Set V)
    (Z L : X → ℝ) (D : X → E) (σ : ℝ) where
  cont : Continuous Z
  tests : Set ((X → ℝ) × (X → E))
  product : ∀ v ∈ S, ∀ q q' : ℝ → ℝ, (∀ s, HasDerivAt q (q' s) s) → Continuous q' →
    (∃ k > σ, ∀ s ≤ k, q s = 0) →
    ((fun x => q (Z x) * A.val v x), (fun x => q (Z x) • A.grad v x +
      (q' (Z x) * A.val v x) • D x)) ∈ tests
  green : ∀ ψ dψ, (ψ,dψ) ∈ tests →
    Integrable (integrand ψ dψ L D) μ ∧ (∫ x, integrand ψ dψ L D x ∂μ) = 0
  trunc : ∀ q q' : ℝ → ℝ, (∀ s, HasDerivAt q (q' s) s) → Continuous q' →
    (∃ k > σ, ∀ s ≤ k, q s ≤ 0) →
    let W := fun x => max (q (Z x)) 0
    let dW := fun x => (if 0 < q (Z x) then q' (Z x) else 0) • D x
    A.Local W dW ∧ Integrable (fun x => W x ^ 2 + ‖dW x‖ ^ 2) μ

def W (α τ : ℝ) (Z : X → ℝ) := fun x => cut α τ (Z x)
def dW (α τ : ℝ) (Z : X → ℝ) (D : X → E) := fun x => dcut α τ (Z x) • D x

section
variable [TopologicalSpace X] [BorelSpace X]

omit [BorelSpace X] in
theorem localized (P : Patch A S Z L D σ) (hα : 0 < α) (hτ : σ < τ) :
    A.Local (W α τ Z) (dW α τ Z D) ∧
    Integrable (fun x => W α τ Z x ^ 2 + ‖dW α τ Z D x‖ ^ 2) μ := by
  let q := fun s => Real.exp (α*s) - Real.exp (α*τ)
  let q' := fun s => α * Real.exp (α*s)
  have hd (s : ℝ) : HasDerivAt q (q' s) s := by
    exact (((hasDerivAt_id' s).const_mul α).exp.sub_const _).congr_deriv
      (by unfold q'; ring)
  have hn : ∀ s ≤ τ, q s ≤ 0 := fun s hs => sub_nonpos.mpr
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hα.le))
  have he := P.trunc q q' hd (by unfold q'; fun_prop) ⟨τ,hτ,hn⟩
  have heq : (fun x => (if 0 < q (Z x) then q' (Z x) else 0) • D x) = dW α τ Z D := by
    funext x
    simp only [dW,dcut,q,q',sub_pos,Real.exp_lt_exp,mul_lt_mul_iff_right₀ hα]
  rw [← heq]
  exact he

theorem weak_exp (P : Patch A S Z L D σ) (hα : 0 < α) (hτ : σ < τ)
    (hL : ∀ᵐ x ∂μ, τ < Z x → 1 ≤ α * (L x + α * ‖D x‖^2))
    (v : V) (hv : v ∈ S) (hn : 0 ≤ᵐ[μ] A.val v) :
    ∫ x, integrand (A.val v) (A.grad v) (W α τ Z) (dW α τ Z D) x ∂μ ≤ 0 := by
  let I := integrand (A.val v) (A.grad v) (W α τ Z) (dW α τ Z D)
  have hi : Integrable I μ := (localized P hα hτ).1.pair v
  have hr (t : ℝ) : Continuous (fun x => ramp t τ (Z x)) := by
    have hc := P.cont
    unfold ramp
    fun_prop
  have hI (t : ℝ) (ht : 0 ≤ t) :
      Integrable (fun x => ramp t τ (Z x) * I x) μ := by
    apply hi.bdd_mul (hr t).aestronglyMeasurable (c := 1)
    filter_upwards with x
    exact (Real.norm_of_nonneg (ramp_bounds ht τ (Z x)).1.1).trans_le
      (ramp_bounds ht τ (Z x)).1.2
  have hlim : Tendsto (fun t : ℝ => ∫ x, ramp t τ (Z x) * I x ∂μ)
      atTop (𝓝 (∫ x, I x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖I x‖) ?_ ?_ hi.norm ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact (hI t ht).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      filter_upwards with x
      rw [norm_mul,Real.norm_of_nonneg (ramp_bounds ht τ (Z x)).1.1]
      exact mul_le_of_le_one_left (norm_nonneg _) (ramp_bounds ht τ (Z x)).1.2
    filter_upwards with x
    rcases lt_or_ge τ (Z x) with hx|hx
    · simpa only [one_mul] using (ramp_limit hx).mul_const (I x)
    have he : I x = 0 := by
      have ht := sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hα.le))
      simp [I,integrand,W,dW,cut,dcut,max_eq_right ht,not_lt.mpr hx]
    simp only [he,mul_zero]
    exact tendsto_const_nhds
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have htst := P.product v hv (multiplier t α τ) (dm t α τ)
    (multiplier_deriv t α τ) (by unfold dm multiplier slope ramp; fun_prop)
    ⟨τ,hτ,fun s hs => by rw [multiplier,(ramp_zero hs t).1,zero_mul]⟩
  obtain ⟨hint,heq⟩ := P.green _ _ htst
  apply le_trans _ heq.le
  apply integral_mono_ae (hI t ht) hint
  filter_upwards [hn,hL] with x hx hy
  exact product_ineq _ _ ht hα hx hy

end

end PLaplace.Dirichlet.Drop.Superlevel
end
