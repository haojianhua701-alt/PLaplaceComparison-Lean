module

public import RegularMetric
public import RegularSecant
public import ChartPatch
public import SmoothWeak
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Local form of the smooth-test weak p-Laplace equation -/

@[expose] public section

noncomputable section
namespace PLaplace.Regular
open Set Filter Topology Metric Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

open PLaplace.VolumeTransfer MeasureTheory

theorem chart_differential {x : M} {y : E} {u : M → ℝ}
    (hy : y ∈ (extChartAt I x).target)
    (hu : MDifferentiableAt I 𝓘(ℝ) u ((extChartAt I x).symm y)) (v : E) :
    fderiv ℝ (u ∘ (extChartAt I x).symm) y v =
      ⟪mgradient I u ((extChartAt I x).symm y),
        mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm y v⟫_ℝ := by
  have hc : ContMDiffAt 𝓘(ℝ,E) I ∞ (extChartAt I x).symm y :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hy)
  have hd := hc.mdifferentiableAt (by simp)
  have h := TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (u ∘ (extChartAt I x).symm) y v
  rw [mvfderiv_comp y hu hd] at h
  exact h.symm.trans (inner_mgradient (I := I) (f := u) (x := (extChartAt I x).symm y)
    (mfderiv 𝓘(ℝ,E) I (extChartAt I x).symm y v)).symm

theorem chart_pair {x : M} {y : E} {u φ : M → ℝ}
    (hy : y ∈ (extChartAt I x).target)
    (hu : MDifferentiableAt I 𝓘(ℝ) u ((extChartAt I x).symm y))
    (hφ : MDifferentiableAt I 𝓘(ℝ) φ ((extChartAt I x).symm y)) (p : ℝ) :
    let e := extChartAt I x
    let F := flux p (mass I x) (cometric I x)
    fderiv ℝ (φ ∘ e.symm) y (F (y,fderiv ℝ (u ∘ e.symm) y)) =
      mass I x y • pairFlux I p u φ (e.symm y) := by
  let e := extChartAt I x
  let D : E →L[ℝ] TangentSpace I (e.symm y) := mfderiv 𝓘(ℝ,E) I e.symm y
  let ξ := fderiv ℝ (u ∘ e.symm) y
  have hr := isInvertible_mfderivWithin_extChartAt_symm (I := I) hy
  rw [ModelWithCorners.Boundaryless.range_eq_univ,mfderivWithin_univ] at hr
  have hi : D.IsInvertible := hr
  have hD : Function.Surjective D := by
    obtain ⟨D',he⟩ := hi
    rw [← he]
    exact D'.surjective
  have hgrad : D (cometric I x y ξ) = mgradient I u (e.symm y) := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨v,rfl⟩ := hD w
    have hk : ξ v = ⟪D (cometric I x y ξ),D v⟫_ℝ :=
      cometric_inner D hi (B := (innerSL ℝ).bilinearComp D D) (fun _ _ => rfl) ξ v
    exact hk.symm.trans (chart_differential hy hu v)
  have hq : ξ (cometric I x y ξ) = ‖mgradient I u (e.symm y)‖ ^ 2 := by
    have he : ξ (cometric I x y ξ) =
        ⟪mgradient I u (e.symm y),D (cometric I x y ξ)⟫_ℝ :=
      chart_differential hy hu _
    rwa [hgrad,real_inner_self_eq_norm_sq] at he
  have hpow : (ξ (cometric I x y ξ)) ^ (p/2-1) =
      ‖mgradient I u (e.symm y)‖ ^ (p-2) := by
    rw [hq,← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have ht : fderiv ℝ (φ ∘ e.symm) y (cometric I x y ξ) =
      ⟪mgradient I u (e.symm y),mgradient I φ (e.symm y)⟫_ℝ := by
    have he : fderiv ℝ (φ ∘ e.symm) y (cometric I x y ξ) =
        ⟪mgradient I φ (e.symm y),D (cometric I x y ξ)⟫_ℝ :=
      chart_differential hy hφ _
    rwa [hgrad,real_inner_comm] at he
  change fderiv ℝ (φ ∘ e.symm) y
    ((mass I x y * (ξ (cometric I x y ξ)) ^ (p/2-1)) • cometric I x y ξ) = _
  rw [map_smul,hpow,ht,smul_eq_mul,smul_eq_mul,mul_assoc]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

local instance regularBorel : MeasurableSpace E := borel E
local instance regularIsBorel : BorelSpace E := ⟨rfl⟩

/-- A weak solution in the smooth-test formulation gives the divergence form equation
in Euclidean coordinates against every smooth test supported in a smaller chart.
No differentiation of the equation is required. -/
theorem weak_chart {x : M} {Ω : Set M} {u : M → ℝ} {f : ℝ → ℝ} {p : ℝ}
    (ho : IsOpen Ω) (hx : x ∈ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : SmoothWeakOn I (TauCeti.riemannianVolume I M) Ω p u f) :
    let e := extChartAt I x
    let U := u ∘ e.symm
    let F := flux p (mass I x) (cometric I x)
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ W : Set E, IsOpen W ∧ e x ∈ W ∧ W ⊆ e.target ∧
      ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ W →
        (∫ y, fderiv ℝ ψ y (F (y,fderiv ℝ U y)) ∂μ) =
          ∫ y, mass I x y * (f (U y) * ψ y) ∂μ := by
  let e := extChartAt I x
  let U := u ∘ e.symm
  let F := flux p (mass I x) (cometric I x)
  let μ := (Module.finBasis ℝ E).addHaar
  let ν := TauCeti.riemannianVolume I M
  obtain ⟨K,hK,hxK,hk,hKΩ,hop,_⟩ := Intrinsic.chart_patch (I := I) x ho hx
  refine ⟨e '' interior K,hop,mem_image_of_mem e hxK,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact e.map_source (hk (interior_subset hy))
  intro ψ hψ hs
  obtain ⟨φ,hφ,hφs,he⟩ := Intrinsic.chart_smooth (I := I) x hK hk hψ hs
  have hc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport φ) hφs
  obtain ⟨_,_,hweak⟩ := hw φ hφ hc (hφs.trans hKΩ)
  have hq (y : M) (hy : y ∉ K) : pairFlux I p u φ y = 0 := by
    have hn : y ∉ tsupport φ := fun h => hy (hφs h)
    have hg : mgradient I φ y = 0 :=
      mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hn).mvfderiv_eq.trans
        mvfderiv_zero)
    simp only [pairFlux,hg,inner_zero_right,mul_zero]
  have hb (y : M) (hy : y ∉ K) : f (u y) * φ y = 0 := by
    have hn : y ∉ tsupport φ := fun h => hy (hφs h)
    rw [(notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds,Pi.zero_apply,mul_zero]
  have heK : (∫ y in K, pairFlux I p u φ y ∂ν) = ∫ y in K, f (u y) * φ y ∂ν := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hq,
        setIntegral_eq_integral_of_forall_compl_eq_zero hb]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y (hy : y ∉ Ω) => hq y (fun h => hy (hKΩ h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y (hy : y ∉ Ω) => hb y (fun h => hy (hKΩ h)))] at hweak
    exact hweak
  have hsc : K ⊆ (chartAt H x).source := by rwa [extChartAt_source] at hk
  have hcK := TauCeti.setIntegral_riemannianVolume_of_subset (I := I) (F := ℝ)
    hsc hK.measurableSet
  unfold ν at heK
  rw [hcK,hcK] at heK
  have ht (y : E) (hy : y ∈ e '' K) : y ∈ e.target ∧ e.symm y ∈ Ω := by
    obtain ⟨t,ht,rfl⟩ := hy
    exact ⟨e.map_source (hk ht),by rw [e.left_inv (hk ht)]; exact hKΩ ht⟩
  have htest (y : E) (hy : y ∈ e.target) : φ ∘ e.symm =ᶠ[𝓝 y] ψ := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hy] with z hz
    exact (he (e.map_target hz)).trans (congrArg ψ (e.right_inv hz))
  have hsub : tsupport ψ ⊆ e '' K := hs.trans (image_mono interior_subset)
  have hzero (y : E) (hy : y ∉ e '' K) : fderiv ℝ ψ y (F (y,fderiv ℝ U y)) = 0 := by
    have hn : y ∉ tsupport ψ := fun h => hy (hsub h)
    rw [fderiv_of_notMem_tsupport _ hn]
    rfl
  have hzero' (y : E) (hy : y ∉ e '' K) : mass I x y * (f (U y) * ψ y) = 0 := by
    have hn : y ∉ tsupport ψ := fun h => hy (hsub h)
    rw [(notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds,Pi.zero_apply,mul_zero,mul_zero]
  change (∫ y, fderiv ℝ ψ y (F (y,fderiv ℝ U y)) ∂μ) =
    ∫ y, mass I x y * (f (U y) * ψ y) ∂μ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero']
  have hm : MeasurableSet (e '' K) :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) x).mono hk)).measurableSet
  refine Eq.trans ?_ (heK.trans ?_)
  · apply setIntegral_congr_fun hm
    intro y hy
    obtain ⟨hy',hyΩ⟩ := ht y hy
    change fderiv ℝ ψ y (F (y,fderiv ℝ U y)) = _
    rw [← (htest y hy').fderiv_eq]
    exact chart_pair hy' ((hu.contMDiffAt (ho.mem_nhds hyΩ)).mdifferentiableAt one_ne_zero)
      ((hφ _).mdifferentiableAt (by simp)) p
  apply setIntegral_congr_fun hm
  intro y hy
  exact congrArg (fun t => mass I x y * (f (U y) * t)) (htest y (ht y hy).1).self_of_nhds

end PLaplace.Regular
end
