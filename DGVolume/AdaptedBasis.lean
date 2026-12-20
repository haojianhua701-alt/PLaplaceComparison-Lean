module

public import PLaplaceApplications

@[expose] public section

/-!
# Orthonormal coordinates at a regular point

The index `none` is the unit vector in the direction of the metric dual
of the differential. The initial basis is used only for its cardinality.
-/

namespace PLaplace.Normal

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

private theorem adapted_inner [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b₀ : Module.Basis (Option ι) ℝ E)
    (L : E →ₗ[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ (b : Module.Basis (Option ι) ℝ E) (c : ℝ), 0 < c ∧
      (∀ i j, Inner.inner ℝ (b i) (b j) = if i = j then 1 else 0) ∧
      ∀ i, L (b i) = if i = none then c else 0 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let v := (InnerProductSpace.toDual ℝ E).symm L.toContinuousLinearMap
  have hv (x : E) : Inner.inner ℝ v x = L x :=
    InnerProductSpace.toDual_symm_apply (y := L.toContinuousLinearMap)
  have hne : v ≠ 0 := by
    intro hz
    apply hL
    ext x
    change L x = 0
    rw [← hv, hz, inner_zero_left]
  have hpos := norm_pos_iff.mpr hne
  have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have ho : Orthonormal ℝ (({none} : Set (Option ι)).domRestrict (fun _ => ‖v‖⁻¹ • v)) :=
    ⟨fun _ => hunit, Subsingleton.pairwise⟩
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (Module.finrank_eq_card_basis b₀)
  have hb₁ : b none = ‖v‖⁻¹ • v := hb none (Set.mem_singleton _)
  have hv₁ : v = ‖v‖ • b none := by
    rw [hb₁, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  refine ⟨b.toBasis, ‖v‖, hpos, fun i j => b.inner_eq_ite i j, ?_⟩
  intro i
  calc
    L (b i) = Inner.inner ℝ v (b i) := (hv _).symm
    _ = Inner.inner ℝ (‖v‖ • b none) (b i) := congrArg (fun z => Inner.inner ℝ z (b i)) hv₁
    _ = if i = none then ‖v‖ else 0 := by
      rw [real_inner_smul_left, b.inner_eq_ite]
      cases i <;> simp

private theorem adapted_core [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (b₀ : Module.Basis (Option ι) ℝ E) (D : InnerProductSpace.Core ℝ E)
    (L : E →ₗ[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ (b : Module.Basis (Option ι) ℝ E) (c : ℝ), 0 < c ∧
      (∀ i j, D.inner (b i) (b j) = if i = j then 1 else 0) ∧
      ∀ i, L (b i) = if i = none then c else 0 := by
  let : NormedAddCommGroup E := @InnerProductSpace.Core.toNormedAddCommGroup ℝ E _ _ _ D
  let : InnerProductSpace ℝ E := @InnerProductSpace.ofCore ℝ E _ _ _ D.toCore
  exact adapted_inner b₀ L hL

/-- A positive definite symmetric form and a nonzero covector determine an adapted
orthonormal basis, oriented so the first covector component is positive. -/
theorem exists_adapted_basis [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (b₀ : Module.Basis (Option ι) ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v)
    (hp : ∀ v : E, v ≠ 0 → 0 < B v v) (L : E →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ (b : Module.Basis (Option ι) ℝ E) (c : ℝ), 0 < c ∧
      (∀ i j, B (b i) (b j) = if i = j then 1 else 0) ∧
      ∀ i, L (b i) = if i = none then c else 0 := by
  let D : InnerProductSpace.Core ℝ E := {
    inner := fun v w => B v w
    conj_inner_symm := fun v w => by simpa using hB w v
    re_inner_nonneg := fun v => by
      by_cases hv : v = 0
      · simp [hv]
      · exact (hp v hv).le
    add_left := fun v w z => by simp
    smul_left := fun v w r => by simp
    definite := fun v hz => by
      by_contra hv
      exact (hp v hv).ne' hz }
  have hne : L.toLinearMap ≠ 0 := by
    intro hz
    apply hL
    ext x
    exact DFunLike.congr_fun hz x
  exact adapted_core b₀ D L.toLinearMap hne

end PLaplace.Normal
