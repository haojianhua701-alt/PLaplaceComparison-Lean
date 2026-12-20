module

public import PLaplaceApplications

@[expose] public section

/-!
# Local charts for approximating Lipschitz tests

On a compact chart neighbourhood the same differential bound works for
every smooth function supported in its interior. In the other direction,
the coordinate expression of a test extends by zero to a Lipschitz function
on the entire model space.
-/

noncomputable section
namespace PLaplace.Intrinsic

open Set Filter Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem compact_lipschitz {ξ : E → ℝ} (hc : HasCompactSupport ξ)
    (hξ : LocallyLipschitz ξ) : ∃ L, LipschitzWith L ξ := by
  obtain ⟨B,hB⟩ := Metric.isBounded_iff.mp (hc.isCompact_range hξ.continuous).isBounded
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) (R+1)) hξ.locallyLipschitzOn
  let C := max L B.toNNReal
  have hLC : (L : ℝ) ≤ (C : ℝ) := NNReal.coe_le_coe.mpr (le_max_left _ _)
  have hBC : B ≤ (C : ℝ) :=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hd : 1 ≤ dist x y
  · exact ((hB (mem_range_self x) (mem_range_self y)).trans hBC).trans
      (le_mul_of_one_le_right C.2 hd)
  by_cases hz : ξ x = 0 ∧ ξ y = 0
  · rw [hz.1,hz.2,dist_self]
    exact mul_nonneg C.2 dist_nonneg
  have hxy : dist x 0 ≤ R+1 ∧ dist y 0 ≤ R+1 := by
    by_cases hx : ξ x = 0
    · have hy := Metric.mem_closedBall.mp (hR
        (subset_tsupport ξ (show ξ y ≠ 0 from fun h => hz ⟨hx,h⟩)))
      constructor <;> linarith only [dist_triangle x y 0, lt_of_not_ge hd, hy]
    have hx' := Metric.mem_closedBall.mp (hR (subset_tsupport ξ hx))
    have ht := dist_triangle y x 0
    rw [dist_comm y x] at ht
    constructor <;> linarith only [ht, lt_of_not_ge hd, hx']
  exact (hL.dist_le_mul x (Metric.mem_closedBall.mpr hxy.1) y
    (Metric.mem_closedBall.mpr hxy.2)).trans (mul_le_mul_of_nonneg_right hLC dist_nonneg)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {K Ω : Set M} {φ : M → ℝ}

/-- Extend the chart expression by zero without enlarging its support. -/
theorem chart_test (x : M) (hk : K ⊆ (extChartAt I x).source)
    (hφ : Test I Ω φ) (hs : tsupport φ ⊆ interior K) :
    ∃ ξ : E → ℝ, (∃ L, LipschitzWith L ξ) ∧ HasCompactSupport ξ ∧
      tsupport ξ ⊆ extChartAt I x '' interior K ∧
      EqOn φ (ξ ∘ extChartAt I x) (extChartAt I x).source := by
  classical
  let e := extChartAt I x
  let ξ := e.target.indicator (φ ∘ e.symm)
  have hsrc : tsupport φ ⊆ e.source := hs.trans (interior_subset.trans hk)
  have hc : IsCompact (e '' tsupport φ) :=
    hφ.1.isCompact.image_of_continuousOn ((continuousOn_extChartAt x).mono hsrc)
  have hsub : tsupport ξ ⊆ e '' tsupport φ := by
    apply closure_minimal _ hc.isClosed
    intro z hz
    change ξ z ≠ 0 at hz
    by_cases ht : z ∈ e.target
    · rw [show ξ z = φ (e.symm z) from indicator_of_mem ht _] at hz
      exact ⟨e.symm z,subset_tsupport φ hz,e.right_inv ht⟩
    exact (hz (indicator_of_notMem ht _)).elim
  have hcompact : HasCompactSupport ξ := hc.of_isClosed_subset (isClosed_tsupport ξ) hsub
  have hloc : LocallyLipschitz ξ := by
    intro z
    by_cases hz : z ∈ tsupport ξ
    · obtain ⟨y, hy, rfl⟩ := hsub hz
      have ht := e.map_source (hsrc hy)
      have hn : e.target ∈ 𝓝 (e y) := (isOpen_extChartAt_target x).mem_nhds ht
      have hΩ : e.symm (e y) ∈ Ω := by
        rw [e.left_inv (hsrc hy)]
        exact hφ.2.1 hy
      obtain ⟨C,s,hs',hC⟩ := hφ.2.2 e.symm (e y) hΩ
        ((contMDiffOn_extChartAt_symm x).contMDiffAt hn)
      refine ⟨C,s ∩ e.target,inter_mem hs' hn,?_⟩
      intro a ha b hb
      rw [show ξ a = φ (e.symm a) from indicator_of_mem ha.2 _,
        show ξ b = φ (e.symm b) from indicator_of_mem hb.2 _]
      exact hC ha.1 hb.1
    refine ⟨0,(tsupport ξ)ᶜ,(isClosed_tsupport ξ).isOpen_compl.mem_nhds hz,?_⟩
    intro a ha b hb
    rw [image_eq_zero_of_notMem_tsupport ha,image_eq_zero_of_notMem_tsupport hb,edist_self]
    exact bot_le
  refine ⟨ξ,compact_lipschitz hcompact hloc,hcompact,hsub.trans (image_mono hs),?_⟩
  intro y hy
  change φ y = e.target.indicator (φ ∘ e.symm) (e y)
  rw [indicator_of_mem (e.map_source hy),Function.comp_apply,e.left_inv hy]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A smooth Euclidean function with support inside the patch has a smooth
zero extension to the manifold, agreeing with it on the full chart. -/
theorem chart_smooth (x : M) (hK : IsCompact K) (hk : K ⊆ (extChartAt I x).source)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ extChartAt I x '' interior K) :
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧ tsupport w ⊆ K ∧
      EqOn w (ψ ∘ extChartAt I x) (extChartAt I x).source := by
  classical
  let e := extChartAt I x
  let w := e.source.indicator (ψ ∘ e)
  have he : EqOn w (ψ ∘ e) e.source := fun _ hy => indicator_of_mem hy _
  have hw : tsupport w ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    change w y ≠ 0 at hy
    by_cases hys : y ∈ e.source
    · have hp : ψ (e y) ≠ 0 := by simpa only [he hys,Function.comp_apply] using hy
      obtain ⟨z,hz,hzy⟩ := hs (subset_tsupport ψ hp)
      have hh : z = y := e.injOn (hk (interior_subset hz)) hys hzy
      exact hh ▸ interior_subset hz
    exact (hy (indicator_of_notMem hys _)).elim
  refine ⟨w,?_,hw,he⟩
  intro y
  by_cases hy : y ∈ e.source
  · have hd : ContMDiffAt I 𝓘(ℝ,E) ∞ e y :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hy)
    exact (hψ.contMDiff.contMDiffAt.comp y hd).congr_of_eventuallyEq
      (he.eventuallyEq_of_mem ((isOpen_extChartAt_source x).mem_nhds hy))
  have hn : y ∉ tsupport w := fun h => hy (hk (hw h))
  exact (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hn)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
private theorem chart_gradient_bound (x : M) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝 x, ∀ w : M → ℝ,
      DifferentiableAt ℝ (w ∘ (extChartAt I x).symm) (extChartAt I x y) →
      ‖mgradient I w y‖ ≤ B * ‖fderiv ℝ (w ∘ (extChartAt I x).symm) (extChartAt I x y)‖ := by
  let A : TangentSpace I x →L[ℝ] E :=
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
  refine ⟨2 * (‖A‖ + 1),by positivity,?_⟩
  filter_upwards [eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm
    (I := I) x (by norm_num : (1:ℝ) < 2)] with y hy w hd
  let D := fderiv ℝ (w ∘ (extChartAt I x).symm) (extChartAt I x y)
  calc
    _ ≤ 2 * ‖D ∘L A‖ := hy w hd
    _ ≤ 2 * (‖D‖ * ‖A‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
    _ ≤ 2 * (‖A‖ + 1) * ‖D‖ := by nlinarith only [norm_nonneg D]

/-- A compact chart neighbourhood with one uniform bound for all the
transplanted gradients. The open neighbourhood is the interior of K. -/
theorem chart_patch (x : M) (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    ∃ K : Set M, IsCompact K ∧ x ∈ interior K ∧ K ⊆ (extChartAt I x).source ∧ K ⊆ Ω ∧
      IsOpen (extChartAt I x '' interior K) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ →
        tsupport ψ ⊆ extChartAt I x '' interior K →
        ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧ tsupport w ⊆ K ∧
          EqOn w (ψ ∘ extChartAt I x) (extChartAt I x).source ∧
          ∀ y ∈ K, ‖mgradient I w y‖ ≤ B * ‖fderiv ℝ ψ (extChartAt I x y)‖ := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨B,hB,hbound⟩ := chart_gradient_bound (I := I) x
  have hsrc : (extChartAt I x).source ∈ 𝓝 x :=
    (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
  obtain ⟨K,hK,hxK,hsub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hsrc (inter_mem (hΩ.mem_nhds hx) hbound)))
  have hs := hsub.trans interior_subset
  have hk : K ⊆ (extChartAt I x).source := fun _ hy => (hs hy).1
  refine ⟨K,hK,hxK,hk,fun _ hy => (hs hy).2.1,?_,B,hB,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact extChartAt_image_nhds_mem_nhds_of_mem_interior_range (hk (interior_subset hy))
      (by simp [I.range_eq_univ]) (isOpen_interior.mem_nhds hy)
  intro ψ hψ hψs
  obtain ⟨w,hw,hws,he⟩ := chart_smooth (I := I) x hK hk hψ hψs
  refine ⟨w,hw,hws,he,?_⟩
  intro y hy
  let e := extChartAt I x
  have heq : w ∘ e.symm =ᶠ[𝓝 (e y)] ψ := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (e.map_source (hk hy))] with z hz
    exact (he (e.map_target hz)).trans (congrArg ψ (e.right_inv hz))
  have hd := ((hψ.differentiable (by simp) (e y)).hasFDerivAt).congr_of_eventuallyEq heq
  have hb := (hs hy).2.2 w hd.differentiableAt
  rw [hd.fderiv] at hb
  exact hb

end PLaplace.Intrinsic
end
