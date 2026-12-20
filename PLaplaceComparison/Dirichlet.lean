module

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

@[expose] public section


/-!
# The variational step of Lemma 2.2

On a real Hilbert space with squared norm equal to mass plus scaled
Dirichlet energy, ellipticity gives coercivity with constant min(1, a).
We construct the solution operator and bound its response to a change of
forcing. Identifying the Hilbert space on a manifold ball and proving
the subsequent pointwise estimate are separate steps.
-/

namespace PLaplace.Dirichlet

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {B : V →L[ℝ] V →L[ℝ] ℝ} {a : ℝ}

theorem lower_bound (mass energy : V → ℝ)
    (hm : ∀ v, 0 ≤ mass v) (he : ∀ v, 0 ≤ energy v)
    (hn : ∀ v, ‖v‖ * ‖v‖ = mass v + energy v)
    (hell : ∀ v, mass v + a * energy v ≤ B v v) (v : V) :
    min 1 a * ‖v‖ * ‖v‖ ≤ B v v := by
  rw [mul_assoc, hn v, mul_add]
  apply le_trans _ (hell v)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (min_le_right 1 a) (he v))
  exact (mul_le_mul_of_nonneg_right (min_le_left 1 a) (hm v)).trans_eq (one_mul _)

variable [CompleteSpace V]

theorem existsUnique_solution (hB : IsCoercive B) (ℓ : StrongDual ℝ V) :
    ∃! u : V, ∀ v : V, B u v = ℓ v :=
  hB.existsUnique_forall_eq ℓ

theorem solution_bound {c : ℝ} (hB : IsCoercive B)
    (h : ∀ v, c * ‖v‖ * ‖v‖ ≤ B v v) (ℓ : StrongDual ℝ V) :
    c * ‖hB.solutionOfFunctional ℓ‖ ≤ ‖ℓ‖ := by
  let u := hB.solutionOfFunctional ℓ
  change c * ‖u‖ ≤ ‖ℓ‖
  by_cases hu : u = 0
  · rw [hu, norm_zero, mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
  calc
    c * ‖u‖ * ‖u‖ ≤ B u u := h u
    _ = ℓ u := hB.apply_solutionOfFunctional_eq ℓ u
    _ ≤ ‖ℓ u‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖ℓ‖ * ‖u‖ := ℓ.le_opNorm u

theorem solution_operator (ha : 0 < a) (mass energy : V → ℝ)
    (hm : ∀ v, 0 ≤ mass v) (he : ∀ v, 0 ≤ energy v)
    (hn : ∀ v, ‖v‖ * ‖v‖ = mass v + energy v)
    (hell : ∀ v, mass v + a * energy v ≤ B v v) :
    ∃ S : StrongDual ℝ V →L[ℝ] V,
      (∀ (ℓ : StrongDual ℝ V) (u : V), (∀ v, B u v = ℓ v) ↔ u = S ℓ) ∧
      ∀ ℓ₁ ℓ₂, min 1 a * ‖S ℓ₁ - S ℓ₂‖ ≤ ‖ℓ₁ - ℓ₂‖ := by
  have h := lower_bound mass energy hm he hn hell
  have hB : IsCoercive B := ⟨min 1 a, lt_min one_pos ha, h⟩
  refine ⟨hB.solutionOfFunctional, ?_, ?_⟩
  · intro ℓ u
    refine ⟨fun hu => hB.eq_solutionOfFunctional hu, ?_⟩
    rintro rfl
    exact hB.apply_solutionOfFunctional_eq ℓ
  · intro ℓ₁ ℓ₂
    rw [← map_sub]
    exact solution_bound hB h (ℓ₁ - ℓ₂)

end PLaplace.Dirichlet
