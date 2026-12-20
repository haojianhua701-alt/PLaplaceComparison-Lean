module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Finite-dimensional calculations at a regular point

The frame is adapted to the gradient. The distinguished entry is represented
by a real number, and the remaining directions by a nonempty finite type
`ι`. The lemmas check the algebra after differentiating the flux, including
the equality case in the tangential trace inequality. They do not perform
covariant differentiation or invoke a maximum principle.
-/

namespace PLaplace.Bochner

variable {ι : Type*} [Fintype ι]

/-- Sum of squares of the matrix entries in the orthonormal frame. -/
noncomputable def energy (M : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- Trace of the tangential block. -/
noncomputable def tr (M : ι → ι → ℝ) : ℝ := ∑ i, M i i

theorem energy_nonneg (M : ι → ι → ℝ) : 0 ≤ energy M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_eq_zero (M : ι → ι → ℝ) :
    energy M = 0 ↔ ∀ i j, M i j = 0 := by
  unfold energy
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), sq_eq_zero_iff]

section Trace

variable [DecidableEq ι]

/-- Remove a scalar multiple of the identity. -/
noncomputable def shift (M : ι → ι → ℝ) (c : ℝ) (i j : ι) : ℝ :=
  M i j - if i = j then c else 0

theorem shift_energy (M : ι → ι → ℝ) (c : ℝ) :
    energy (shift M c) = energy M - 2 * c * tr M + (Fintype.card ι : ℝ) * c ^ 2 := by
  have hrow (i : ι) :
      (∑ j, shift M c i j ^ 2) = (∑ j, M i j ^ 2) + (c ^ 2 - 2 * c * M i i) := by
    calc
      _ = ∑ j, (M i j ^ 2 + if i = j then c ^ 2 - 2 * c * M i j else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j
        · rw [shift, ite_eq_left hij, ite_eq_left hij]
          ring
        · simp [shift, hij]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  unfold energy tr
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

variable [Nonempty ι]

/-- Orthogonal trace decomposition used at contact in Lemma 3.1. -/
theorem trace_split (M : ι → ι → ℝ) :
    energy M = energy (shift M (tr M / Fintype.card ι)) + tr M ^ 2 / Fintype.card ι := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [shift_energy]
  field_simp
  ring

theorem trace_bound (M : ι → ι → ℝ) :
    tr M ^ 2 / Fintype.card ι ≤ energy M := by
  classical
  rw [trace_split]
  exact le_add_of_nonneg_left (energy_nonneg _)

theorem trace_equality (M : ι → ι → ℝ) :
    energy M = tr M ^ 2 / Fintype.card ι ↔
      ∀ i j, M i j = if i = j then tr M / Fintype.card ι else 0 := by
  rw [trace_split, add_eq_right, energy_eq_zero]
  simp only [shift, sub_eq_zero]

/-- If the maximum principle and the Riccati identity give opposite
inequalities, both the Ricci bound and the trace bound are equalities. -/
theorem contact_rigidity (M : ι → ι → ℝ) (h h' ric K : ℝ)
    (htr : tr M = h)
    (hric : -(Fintype.card ι : ℝ) * K ^ 2 ≤ ric)
    (hode : h' + h ^ 2 / (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) * K ^ 2)
    (hmax : energy M + ric + h' ≤ 0) :
    ric = -(Fintype.card ι : ℝ) * K ^ 2 ∧
      ∀ i j, M i j = if i = j then h / Fintype.card ι else 0 := by
  subst h
  have htrace := trace_bound M
  constructor
  · linarith
  · apply (trace_equality M).mp
    linarith

end Trace

/-- Coefficients in Lemma 2.1 after the chain rule for the power of the
gradient length. The vector `mixed` represents the first row off the diagonal. -/
theorem power_coefficients (p ℓ a : ℝ) (mixed : ι → ℝ) (M : ι → ι → ℝ) :
    (a ^ 2 + 2 * (∑ i, mixed i ^ 2) + energy M) +
      (p - 2) * (a ^ 2 + ∑ i, mixed i ^ 2) +
      2 * (ℓ - 1) * ((p - 1) * a ^ 2 + ∑ i, mixed i ^ 2) =
    (p - 1) * (2 * ℓ - 1) * a ^ 2 + (2 * ℓ + p - 2) * (∑ i, mixed i ^ 2) +
      energy M := by ring

/-- Algebra of the cancellation in Lemma 2.3. Here `W` denotes the
gradient length to the power `p`, `D` the weighted drift pairing, and
`B` the weighted Hessian and Ricci contribution. -/
theorem correction_cancellation (p W h h' B D : ℝ) :
    (B + p * (p - 1) * D + (p * h + h') * W) +
      (-h' * W - (p - 1) * h * W - h ^ 2) =
      B + p * (p - 1) * D + h * W - h ^ 2 := by ring

end PLaplace.Bochner
