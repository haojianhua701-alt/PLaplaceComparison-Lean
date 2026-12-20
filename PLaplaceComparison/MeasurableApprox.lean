module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace PLaplace.Intrinsic
open Set Filter Topology

/-- Local measurable comparisons with arbitrarily small multiplicative
distortion imply measurability. The local functions may depend on the point
and on the distortion, and need not agree on overlapping neighborhoods. -/
theorem measurable_of_local_distortion {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {h : M → ℝ}
    (h0 : ∀ x, 0 ≤ h x)
    (happrox : ∀ r : ℝ, 1 < r → ∀ x : M, ∃ g : M → ℝ, Measurable g ∧
      ∀ᶠ y in 𝓝 x, h y ≤ r * g y ∧ g y ≤ r * h y) :
    Measurable h := by
  apply measurable_of_Ioi
  intro a
  rcases lt_or_ge a 0 with ha | _
  · have he : h ⁻¹' Ioi a = univ := eq_univ_of_forall (fun x => ha.trans_le (h0 x))
    rw [he]
    exact MeasurableSet.univ
  have between (r : ℝ) (hr : 1 < r) :
      ∃ A : Set M, MeasurableSet A ∧ h ⁻¹' Ioi (r * (r * a)) ⊆ A ∧ A ⊆ h ⁻¹' Ioi a := by
    have hr0 := zero_lt_one.trans hr
    choose g hg hloc using happrox r hr
    let U (x : M) := interior {y | h y ≤ r * g x y ∧ g x y ≤ r * h y}
    have hopen (x : M) : IsOpen (U x) := isOpen_interior
    have hcover : univ ⊆ ⋃ x, U x := by
      intro x _
      exact mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hloc x)⟩
    obtain ⟨J,hJ,hsub⟩ := isLindelof_univ.elim_countable_subcover U hopen hcover
    have hcomp (x y : M) (hy : y ∈ U x) : h y ≤ r * g x y ∧ g x y ≤ r * h y :=
      interior_subset hy
    refine ⟨⋃ x ∈ J, U x ∩ (g x ⁻¹' Ioi (r * a)),?_,?_,?_⟩
    · apply MeasurableSet.biUnion hJ
      exact fun x _ => (hopen x).measurableSet.inter ((hg x) measurableSet_Ioi)
    · intro y hy
      obtain ⟨x,hx,hu⟩ := mem_iUnion₂.mp (hsub (mem_univ y))
      have hlt : r * (r * a) < h y := hy
      exact mem_iUnion₂.mpr ⟨x,hx,hu,(mul_lt_mul_iff_right₀ hr0).mp
        (hlt.trans_le (hcomp x y hu).1)⟩
    intro y hy
    obtain ⟨x,_,hu,hg'⟩ := mem_iUnion₂.mp hy
    have hlt : r * a < g x y := hg'
    exact (mul_lt_mul_iff_right₀ hr0).mp (hlt.trans_le (hcomp x y hu).2)
  let r (n : ℕ) := 1 + 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 1 < r n := lt_add_of_pos_right _
    (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
  have ht : Tendsto r atTop (𝓝 1) := by
    simpa only [r,add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => r n * (r n * a)) atTop (𝓝 a) := by
    simpa only [one_mul] using ht.mul (ht.mul_const a)
  choose A hA hleft hright using fun n : ℕ => between (r n) (hr n)
  have he : h ⁻¹' Ioi a = ⋃ n, A n := by
    apply Subset.antisymm _ (iUnion_subset hright)
    intro x hx
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (show a < h x from hx))).exists
    exact mem_iUnion.mpr ⟨n,hleft n hn⟩
  rw [he]
  exact MeasurableSet.iUnion hA

end PLaplace.Intrinsic
