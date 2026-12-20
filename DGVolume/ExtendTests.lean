module

public import Mollify
public import ChartPatch
public import ChartLimit
public import LocalizeTests
public import SmoothWeak

@[expose] public section

/-! # From the distributional equation to compactly supported Lipschitz tests

We mollify only after passing to a smaller coordinate patch. Chartwise
null sets pull back to null sets for the volume measure in the equation.
The same compact set and gradient bound work for the entire sequence.
-/

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Set Filter MeasureTheory Topology TauCeti.Manifold PLaplace.Intrinsic
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] {ν : Measure M} {Ω : Set M}
  {p : ℝ} {u φ ψ : M → ℝ} {f : ℝ → ℝ}

variable [I.Boundaryless] [BorelSpace M] [ProperSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsLocallyFiniteMeasure ν]

theorem admissible_neighborhood (hac : ν ≪ TauCeti.riemannianVolume I M)
    (hΩ : IsOpen Ω) (hp : 1 < p) (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : SmoothWeakOn I ν Ω p u f)
    (x : M) (hx : x ∈ Ω) :
    ∃ V ∈ 𝓝 x, ∀ φ : M → ℝ, Test I Ω φ → tsupport φ ⊆ V → Admissible I ν Ω p u f φ := by
  classical
  borelize E
  obtain ⟨K,hK,hxK,hk,hkΩ,hV,B,hB,hpatch⟩ := chart_patch (I := I) x hΩ hx
  refine ⟨interior K,isOpen_interior.mem_nhds hxK,?_⟩
  intro φ hφ hs
  obtain ⟨ξ,⟨L,hL⟩,hc,hξ,he⟩ := chart_test (I := I) x hk hφ hs
  obtain ⟨F,S,C,hC,_,hS,hF,hFS,hFC,hFL,hval,ha⟩ :=
    PLaplace.Smoothing.mollify hL hc hV hξ
  choose w hw' hs' he' hg using fun j => hpatch (F j) (hF j) ((hFS j).trans hS)
  have hsk := hs.trans (interior_subset : interior K ⊆ K)
  have hD := ae_chart_limit volume hac hk hsk he hs' he' hF ha
  have hn (j : ℕ) (y : M) (hy : y ∉ K) : w j y = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hs' j h))).eq_of_nhds
  refine admissible_of_smooth_limit hΩ hp hd hw hK hkΩ
    (C := C) (B := B * (L:ℝ)) hw' hs' ?_ ?_ ?_ hD
  · intro j y
    by_cases hy : y ∈ K
    · rw [he' j (hk hy)]
      exact hFC j _
    rw [hn j y hy, norm_zero]
    exact hC.le
  · exact fun j y hy => (hg j y hy).trans (mul_le_mul_of_nonneg_left (hFL j _) hB.le)
  · intro y
    by_cases hy : y ∈ K
    · rw [he (hk hy)]
      exact (hval _).congr' (Eventually.of_forall fun j => (he' j (hk hy)).symm)
    have hz : φ y = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hsk h))).eq_of_nhds
    rw [hz]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => (hn j y hy).symm)

variable [IsRiemannianManifold I M]

/-- Admissibility of every compactly supported test locally Lipschitz
in charts follows from the weak identity against smooth tests. -/
theorem SmoothWeakOn.extend (hw : SmoothWeakOn I ν Ω p u f)
    (hac : ν ≪ TauCeti.riemannianVolume I M) (hΩ : IsOpen Ω)
    (hp : 1 < p) (hd : ContMDiffOn I 𝓘(ℝ) 1 u Ω) : WeakOn I ν Ω p u f := by
  classical
  have he (x : M) : ∃ V : Set M, V ∈ 𝓝 x ∧ (x ∈ Ω → ∀ φ : M → ℝ,
      Test I Ω φ → tsupport φ ⊆ V → Admissible I ν Ω p u f φ) := by
    by_cases hx : x ∈ Ω
    · obtain ⟨V,hV,h⟩ := admissible_neighborhood hac hΩ hp hd hw x hx
      exact ⟨V,hV,fun _ => h⟩
    exact ⟨univ,univ_mem,fun h => (hx h).elim⟩
  choose U hU hlocal using he
  intro φ hφ
  have ht := test_localize hφ U (fun x _ => hU x) (Admissible I ν Ω p u f)
    Admissible.zero (fun _ _ _ _ ha hb => ha.add hb) hlocal
  exact ht.2

end PLaplace.VolumeTransfer
end
