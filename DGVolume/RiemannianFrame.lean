module

public import AdaptedValue
public import ChartInner
public import ChartMetric

@[expose] public section

/-! # The chart and scalar used for the pointwise Bochner identities -/

noncomputable section
namespace PLaplace.Normal
open Set Filter Topology Bundle Manifold TauCeti.Manifold
open scoped Manifold InnerProductSpace ContDiff Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The metric and scalar in a constructed chart agree with the pullbacks
of the original Riemannian metric and scalar. The first basis vector has
unit length and points along the gradient. -/
def Represents {ι : Type*} [Fintype ι] (x : M) (V : M → ℝ) (d : LocalData ι E) : Prop :=
  let z := extChartAt I x x
  let F := (extChartAt I x).symm
  ∃ (e : OpenPartialHomeomorph E E) (b : Module.Basis (Option ι) ℝ E),
    z ∈ e.source ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    e z = z ∧ fderiv ℝ e z = ContinuousLinearMap.id ℝ E ∧ d.x = z ∧ d.e = b ∧
    d.V = (V ∘ F) ∘ e ∧ d.c = ‖mgradient I V x‖ ∧
    mgradient I V x = (show TangentSpace I x from d.c • b none) ∧
    ∀ᶠ y in 𝓝 z, ∀ i j, d.G i j y =
      ⟪mfderiv 𝓘(ℝ,E) I F (e y) (fderiv ℝ e y (b i)),
        mfderiv 𝓘(ℝ,E) I F (e y) (fderiv ℝ e y (b j))⟫_ℝ

theorem regular_frame_with_basis {ι : Type*} [Fintype ι] (x : M) (V : M → ℝ)
    (b₀ : Module.Basis (Option ι) ℝ E)
    (hv : ContMDiffAt I 𝓘(ℝ) 3 V x) (hreg : mgradient I V x ≠ 0) :
    ∃ d : LocalData ι E, Represents I x V d := by
  let z := extChartAt I x x
  let F := (extChartAt I x).symm
  obtain ⟨hV,hv0,hpos⟩ := chart_scalar x V hv hreg
  obtain ⟨B,hB,hB'⟩ := chart_metric (I := I) x
  have hs : ∀ᶠ y in 𝓝 z, ∀ v w, B y v w = B y w v := by
    filter_upwards [hB'] with y hy v w
    rw [hy,hy,real_inner_comm]
  have hp (v : E) (hv' : v ≠ 0) : 0 < B z v v := by
    rw [hB'.self_of_nhds]
    exact hpos v hv'
  obtain ⟨e,b,d,hsr,he,hei,hez,h1,hd,he',hdv,hg,_⟩ :=
    normal_coordinates b₀ z (V ∘ F) B hV hv0 hB hs hp
  have hb (i j) : B z (b i) (b j) = if i=j then 1 else 0 := by
    have hh := d.hG0 i j
    rw [hd,hg,pull_metric,hez,h1] at hh
    exact hh
  let g : E := mgradient I V x
  have hinner (v w : E) : B z v w =
      ⟪(show TangentSpace I x from v), (show TangentSpace I x from w)⟫_ℝ :=
    (hB'.self_of_nhds v w).trans (chart_inner I x v w)
  have hL (i) : B z g (b i) = if i = none then d.c else 0 := by
    have hh := d.dv i
    have hV' : ContDiffAt ℝ 3 (V ∘ F) (e z) := by rw [hez]; exact hV
    rw [hd,he',hdv,part,fderiv_comp z (hV'.differentiableAt (by norm_num))
      (he.differentiable (by simp) z),h1,hez] at hh
    rw [hinner]
    exact (chart_gradient_pair I x V (b i)).symm.trans hh
  obtain ⟨hgrad,hval⟩ := adapted_value b (B z) hp hb g d.c hL
  have hc' : d.c = ‖mgradient I V x‖ := by
    rw [hinner] at hval
    change ⟪mgradient I V x, mgradient I V x⟫_ℝ = d.c ^ 2 at hval
    rw [real_inner_self_eq_norm_sq] at hval
    nlinarith [d.hc,norm_nonneg (mgradient I V x)]
  refine ⟨d,e,b,hsr,he,hei,hez,h1,hd,he',hdv,hc',hgrad,?_⟩
  have ht : Tendsto e (𝓝 z) (𝓝 z) := by
    simpa [hez] using (he.continuous.continuousAt (x := z)).tendsto
  filter_upwards [ht.eventually hB'] with y hy i j
  rw [hg,pull_metric]
  exact hy _ _

theorem regular_frame (x : M) (V : M → ℝ) (hn : 2 ≤ Module.finrank ℝ E)
    (hv : ContMDiffAt I 𝓘(ℝ) 3 V x) (hreg : mgradient I V x ≠ 0) :
    ∃ d : LocalData (Fin (Module.finrank ℝ E - 1)) E, Represents I x V d := by
  let ι := Fin (Module.finrank ℝ E - 1)
  have hc : Fintype.card (Option ι) = Module.finrank ℝ E := by
    simp only [ι,Fintype.card_option,Fintype.card_fin]
    omega
  let b₀ := (Module.finBasis ℝ E).reindex (Fintype.equivFinOfCardEq hc).symm
  exact regular_frame_with_basis x V b₀ hv hreg

end PLaplace.Normal
end
