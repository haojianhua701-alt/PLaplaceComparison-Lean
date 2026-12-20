module

public import PLaplaceApplications

@[expose] public section

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology
open scoped ContDiff
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Construct the quadratic correction to the coordinates using the
first derivatives of the metric, with the negative Christoffel sign. -/
theorem metric_jet (b : Module.Basis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v w, B v w = B w v) (h0 : ∀ i j, B (b i) (b j) = if i=j then 1 else 0)
    (D : ι → ι → ι → ℝ) (hs : ∀ i j k, D i j k = D i k j) :
    ∃ A : E →L[ℝ] E →L[ℝ] E, (∀ v w, A v w = A w v) ∧
      ∀ i j k, B (b j) (A (b i) (b k)) + B (A (b i) (b j)) (b k) + D i j k = 0 := by
  let c := fun i j k => (D k i j - D i j k - D j i k) / 2
  have cs (i j k : ι) : c i j k = c j i k := by
    unfold c
    rw [hs k i j]
    ring
  let l := fun i => (b.coord i).toContinuousLinearMap
  let A := ∑ k : ι, ∑ i : ι, ∑ j : ι,
    (l i).smulRight ((l j).smulRight (c i j k • b k))
  refine ⟨A,?_,?_⟩
  · intro v w
    simp only [A,sum_apply,ContinuousLinearMap.smulRight_apply,
      smul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [cs i j k,smul_comm]
  · have hl (i j : ι) : l i (b j) = if j = i then 1 else 0 := by
      simp [l,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
    have ha (i j : ι) : A (b i) (b j) = ∑ k, c i j k • b k := by
      simp [A,hl,ite_smul]
    have hb (i j k : ι) : B (b k) (A (b i) (b j)) = c i j k := by
      simp [ha,map_sum,h0,mul_ite]
    intro i j k
    rw [hB (A (b i) (b j)),hb,hb]
    unfold c
    rw [hs i k j]
    ring

end PLaplace.Normal
end
