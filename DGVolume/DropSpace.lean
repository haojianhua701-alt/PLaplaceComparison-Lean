module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The energy space and the Riesz solution

The scaled gradient is r T^(1/2) ∇. In the energy norm this identifies
the form with the Hilbert inner product. Representatives need only
respect addition and multiplication by constants almost everywhere.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Dirichlet.Drop
open Set Filter Topology MeasureTheory

open scoped InnerProductSpace

variable {X E V : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {h W : X → ℝ} {D : X → E} {B C χ : ℝ}

def integrand (u : X → ℝ) (du : X → E) (v : X → ℝ) (dv : X → E) (x : X) : ℝ :=
  u x * v x + ⟪du x, dv x⟫_ℝ

/-- A Hilbert realization of the zero-boundary space, with the
ordinary truncation and scalar composition rules. -/
structure Space (μ : Measure X) (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  val : V → X → ℝ
  grad : V → X → E
  hm : ∀ u, Measurable (val u)
  hg : ∀ u, AEStronglyMeasurable (fun x => ‖grad u x‖) μ
  add : ∀ u v, val (u+v) =ᵐ[μ] val u + val v
  smul : ∀ (c : ℝ) u, val (c • u) =ᵐ[μ] c • val u
  hi : ∀ u v, Integrable (integrand (val u) (grad u) (val v) (grad v)) μ
  norm : ∀ u v, (∫ x, integrand (val u) (grad u) (val v) (grad v) x ∂μ) = ⟪u,v⟫_ℝ
  negative : ∀ u, ∃ v, ∀ᵐ x ∂μ, val v x = min (val u x) 0 ∧
    grad v x = if val u x ≤ 0 then grad u x else 0
  compose : ∀ u, 0 ≤ᵐ[μ] val u → ∀ F F' : ℝ → ℝ, F 0 = 0 →
    (∀ t ≥ 0, HasDerivAt F (F' t) t) → (∃ L, ∀ t ≥ 0, |F' t| ≤ L) →
    ∃ v, ∀ᵐ x ∂μ, val v x = F (val u x) ∧ grad v x = F' (val u x) • grad u x

namespace Space

variable (A : Space μ E V)

def form (u v : V) := integrand (A.val u) (A.grad u) (A.val v) (A.grad v)

def Sobolev (χ C : ℝ) : Prop :=
  ∀ u, Integrable (fun x => |A.val u x| ^ (2*χ)) μ ∧
    (∫ x, |A.val u x| ^ (2*χ) ∂μ) ^ χ⁻¹ ≤ C * ‖u‖^2

def Solution (h : X → ℝ) (u : V) : Prop :=
  ∀ v, (∫ x, A.form u v x ∂μ) = ∫ x, h x * A.val v x ∂μ

theorem diagonal (u : V) (x : X) : A.form u u x = A.val u x ^ 2 + ‖A.grad u x‖ ^ 2 := by
  rw [form,integrand,real_inner_self_eq_norm_sq,pow_two (A.val u x)]

theorem total (u : V) : (∫ x, A.form u u x ∂μ) = ‖u‖^2 :=
  (A.norm u u).trans (real_inner_self_eq_norm_sq u)

variable [IsProbabilityMeasure μ]

theorem integrable (u : V) :
    Integrable (A.val u) μ ∧ Integrable (fun x => ‖A.grad u x‖) μ := by
  have hi := (integrable_const (1:ℝ) (μ := μ)).add (A.hi u u)
  constructor
  · apply hi.mono' (A.hm u).aestronglyMeasurable
    filter_upwards with x
    change ‖A.val u x‖ ≤ 1 + A.form u u x
    rw [A.diagonal,Real.norm_eq_abs]
    nlinarith only [sq_abs (A.val u x),sq_nonneg (|A.val u x|-1),sq_nonneg (A.val u x),
      sq_nonneg ‖A.grad u x‖]
  apply hi.mono' (A.hg u)
  filter_upwards with x
  change ‖‖A.grad u x‖‖ ≤ 1 + A.form u u x
  rw [A.diagonal,norm_norm]
  nlinarith only [sq_nonneg (‖A.grad u x‖-1),sq_nonneg ‖A.grad u x‖,sq_nonneg (A.val u x)]

theorem mass_norm (u : V) : (∫ x, ‖A.val u x‖ ∂μ) ≤ ‖u‖ := by
  rcases eq_or_ne u 0 with h|h
  · subst u
    have hz : A.val 0 =ᵐ[μ] 0 := by simpa using A.smul 0 0
    have he : (fun x => ‖A.val 0 x‖) =ᵐ[μ] fun _ => (0:ℝ) := by
      filter_upwards [hz] with x hx
      simp [hx]
    rw [integral_congr_ae he]
    simp
  have hi : Integrable (A.form u u) μ := A.hi u u
  have hle := integral_mono_ae (((A.integrable u).1.norm).const_mul (2*‖u‖))
    ((integrable_const (‖u‖^2) (μ := μ)).add hi) (by
      filter_upwards with x
      change 2*‖u‖ * ‖A.val u x‖ ≤ ‖u‖^2 + A.form u u x
      rw [A.diagonal,Real.norm_eq_abs]
      nlinarith only [sq_nonneg (‖u‖-|A.val u x|),sq_abs (A.val u x),sq_nonneg ‖A.grad u x‖])
  rw [integral_const_mul,integral_add' (integrable_const _) hi,integral_const,probReal_univ,
    one_smul,A.total] at hle
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  linarith only [hle]

variable [CompleteSpace V]

theorem solve (hh : AEStronglyMeasurable h μ) (hB : ∀ᵐ x ∂μ, ‖h x‖ ≤ B) :
    ∃! u, A.Solution h u := by
  have hi (u : V) := (A.integrable u).1.bdd_mul hh hB
  let ℓ : V →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ x, h x * A.val u x ∂μ
      map_add' := by
        intro u v
        rw [← integral_add (hi u) (hi v)]
        apply integral_congr_ae
        filter_upwards [A.add u v] with x hx
        rw [hx,Pi.add_apply,mul_add]
      map_smul' := by
        intro c u
        change _ = c * _
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [A.smul c u] with x hx
        rw [hx,Pi.smul_apply,smul_eq_mul,mul_left_comm] }
  have hb (u : V) : ‖ℓ u‖ ≤ max B 0 * ‖u‖ := by
    have hn := le_max_right B 0
    apply (norm_integral_le_integral_norm _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (A.mass_norm u) hn)
    rw [← integral_const_mul]
    apply integral_mono_ae (hi u).norm ((A.integrable u).1.norm.const_mul _)
    filter_upwards [hB] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (norm_nonneg _)
  let F := ℓ.mkContinuous (max B 0) hb
  let P := (InnerProductSpace.toDual ℝ V).symm F
  have hp (v : V) : ⟪P,v⟫_ℝ = ∫ x, h x * A.val v x ∂μ :=
    InnerProductSpace.toDual_symm_apply
  refine ⟨P,fun v => (A.norm P v).trans (hp v),?_⟩
  intro u hu
  apply ext_inner_right ℝ
  intro v
  exact (A.norm u v).symm.trans ((hu v).trans (hp v).symm)

end Space

end PLaplace.Dirichlet.Drop
end
