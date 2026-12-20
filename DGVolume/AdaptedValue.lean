module

public import NormalCoordinates

@[expose] public section

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology
open scoped ContDiff Classical
variable {ι E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Identify the representing vector from the two metric equations. -/
theorem adapted_value (b : Module.Basis (Option ι) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hp : ∀ v : E, v ≠ 0 → 0 < B v v)
    (h0 : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (g : E) (c : ℝ) (hL : ∀ i, B g (b i) = if i = none then c else 0) :
    g = c • b none ∧ B g g = c^2 := by
  have h : (B g).toLinearMap = (B (c • b none)).toLinearMap := by
    apply b.ext
    intro i
    change B g (b i) = B (c • b none) (b i)
    simp [hL,h0,mul_ite,eq_comm]
  have he : g = c • b none := by
    by_contra hne
    have ht := hp _ (sub_ne_zero.mpr hne)
    have he' : B g = B (c • b none) := ContinuousLinearMap.coe_injective h
    rw [map_sub B,he',sub_self] at ht
    exact lt_irrefl (0:ℝ) ht
  refine ⟨he,?_⟩
  rw [he]
  simp [h0,sq]

end PLaplace.Normal
end
