module

public import RegularFlux
public import RegularWeak
public import Mollify
public import Mathlib.MeasureTheory.Group.Integral

/-! # Difference equations and ellipticity at regular points of weak solutions -/

@[expose] public section

noncomputable section
namespace PLaplace.Regular
open Set Filter Topology Metric Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open MeasureTheory

section Translate

variable [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsLocallyFiniteMeasure μ] [μ.IsAddRightInvariant]

omit [μ.IsAddRightInvariant] in
private theorem test_integrals {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {F : E → E} {G : E → ℝ}
    (hF : ContinuousOn F (tsupport ψ)) (hG : ContinuousOn G (tsupport ψ)) :
    Integrable (fun y => fderiv ℝ ψ y (F y)) μ ∧ Integrable (fun y => G y * ψ y) μ := by
  constructor
  · apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport ψ)
    · exact ContinuousOn.integrableOn_compact hc.isCompact
        ((hψ.continuous_fderiv (by simp)).continuousOn.clm_apply hF)
    intro y hy
    change fderiv ℝ ψ y (F y) = 0
    rw [fderiv_of_notMem_tsupport _ hy]
    rfl
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport ψ)
  · exact ContinuousOn.integrableOn_compact hc.isCompact (hG.mul hψ.continuous.continuousOn)
  intro y hy
  change G y * ψ y = 0
  rw [(notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds,Pi.zero_apply,mul_zero]

/-- Translate the test and subtract. The support condition is exact and
requires no differentiability of the flux. -/
theorem difference_equation {W : Set E} {F : E → E} {G : E → ℝ}
    (hF : ContinuousOn F W) (hG : ContinuousOn G W)
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ W →
      (∫ y, fderiv ℝ ψ y (F y) ∂μ) = ∫ y, G y * ψ y ∂μ)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ W) (v : E) (hv : ∀ y ∈ tsupport ψ, y + v ∈ W) :
    (∫ y, fderiv ℝ ψ y (F (y+v) - F y) ∂μ) =
      ∫ y, (G (y+v) - G y) * ψ y ∂μ := by
  have htest : tsupport (fun y => ψ (y-v)) ⊆ W := by
    intro y hy
    have ht : y-v ∈ tsupport ψ := by
      by_contra hn
      refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
      have hsub : ContinuousAt (fun z : E => z-v) y := continuousAt_id.sub continuousAt_const
      exact (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto hsub.tendsto
    simpa using hv (y-v) ht
  have he := hw (fun y => ψ (y-v)) (hψ.comp (contDiff_id.sub contDiff_const)) htest
  rw [← integral_add_right_eq_self _ v, ← integral_add_right_eq_self (fun y => G y * ψ (y-v)) v] at he
  simp only [fderiv_comp_sub,add_sub_cancel_right] at he
  have ht : ContinuousOn (fun y => y + v) (tsupport ψ) :=
    (continuous_id.add continuous_const).continuousOn
  obtain ⟨h1,h2⟩ := test_integrals (μ := μ) hψ hc (hF.mono hs) (hG.mono hs)
  obtain ⟨h3,h4⟩ := test_integrals (μ := μ) hψ hc (hF.comp ht (fun _ hy => hv _ hy))
    (hG.comp ht (fun _ hy => hv _ hy))
  simp only [Function.comp_def] at h3 h4
  simp only [map_sub,sub_mul]
  rw [integral_sub h3 h1,integral_sub h4 h2,he,hw ψ hψ hs]

end Translate

section Lipschitz

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Extend a smooth-test divergence identity to compactly supported Lipschitz
tests. A single exceptional set controls all directions in the mollifier limit,
so the vector F y is allowed to depend on y. -/
theorem lipschitz_tests {W : Set E} {F : E → E} {G : E → ℝ}
    (ho : IsOpen W) (hF : ContinuousOn F W) (hG : ContinuousOn G W)
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      (∫ y, fderiv ℝ ψ y (F y) ∂μ) = ∫ y, G y * ψ y ∂μ)
    {ψ : E → ℝ} {L : NNReal} (hψ : LipschitzWith L ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ W) :
    (∫ y, fderiv ℝ ψ y (F y) ∂μ) = ∫ y, G y * ψ y ∂μ := by
  obtain ⟨φ,K,C,_,hK,hKW,hsmooth,hsupp,hbound,hder,hlim,hD⟩ :=
    Smoothing.mollify_haar μ hψ hc ho hs
  have hcomp (j : ℕ) : HasCompactSupport (φ j) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hsupp j)
  have hi (j : ℕ) := test_integrals (μ := μ) (hsmooth j) (hcomp j)
    (hF.mono ((hsupp j).trans hKW)) (hG.mono ((hsupp j).trans hKW))
  let A := K.indicator (fun y => (L:ℝ) * ‖F y‖)
  let B := K.indicator (fun y => ‖G y‖ * C)
  have hA : Integrable A μ :=
    ((continuousOn_const.mul (hF.mono hKW).norm).integrableOn_compact hK).integrable_indicator
      hK.measurableSet
  have hB : Integrable B μ :=
    (((hG.mono hKW).norm.mul continuousOn_const).integrableOn_compact hK).integrable_indicator
      hK.measurableSet
  have h1 := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun j y => fderiv ℝ (φ j) y (F y)) (f := fun y => fderiv ℝ ψ y (F y))
    A (fun j => (hi j).1.aestronglyMeasurable) hA
    (fun j => Eventually.of_forall fun y => by
      change ‖fderiv ℝ (φ j) y (F y)‖ ≤ A y
      by_cases hy : y ∈ K
      · rw [show A y = (L:ℝ) * ‖F y‖ from indicator_of_mem hy _]
        exact ((fderiv ℝ (φ j) y).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hder j y) (norm_nonneg _))
      have hn : y ∉ tsupport (φ j) := fun h => hy (hsupp j h)
      simp [A,hy,fderiv_of_notMem_tsupport _ hn])
    (hD.mono fun y hy => hy.2 (F y))
  have h2 := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun j y => G y * φ j y) (f := fun y => G y * ψ y)
    B (fun j => (hi j).2.aestronglyMeasurable) hB
    (fun j => Eventually.of_forall fun y => by
      change ‖G y * φ j y‖ ≤ B y
      by_cases hy : y ∈ K
      · rw [show B y = ‖G y‖ * C from indicator_of_mem hy _,norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound j y) (norm_nonneg _)
      have hn : y ∉ tsupport (φ j) := fun h => hy (hsupp j h)
      simp [B,hy,(notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds])
    (Eventually.of_forall fun y => (hlim y).const_mul _)
  exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall fun j =>
    hw _ (hsmooth j) (hcomp j) ((hsupp j).trans hKW))) h2

/-- Test the finite difference equation by a Lipschitz function. In
particular, the test can contain a first difference of a C¹ solution. -/
theorem lipschitz_difference {W : Set E} {F : E → E} {G : E → ℝ}
    (ho : IsOpen W) (hF : ContinuousOn F W) (hG : ContinuousOn G W)
    (hw : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ W →
      (∫ y, fderiv ℝ ψ y (F y) ∂μ) = ∫ y, G y * ψ y ∂μ)
    {ψ : E → ℝ} {L : NNReal} (hψ : LipschitzWith L ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ W) (v : E) (hv : ∀ y ∈ tsupport ψ, y + v ∈ W) :
    (∫ y, fderiv ℝ ψ y (F (y+v) - F y) ∂μ) =
      ∫ y, (G (y+v) - G y) * ψ y ∂μ := by
  let V := W ∩ (fun y => y + v) ⁻¹' W
  have hV : IsOpen V := ho.inter (ho.preimage (continuous_id.add continuous_const))
  have ht : ContinuousOn (fun y => y + v) V := (continuous_id.add continuous_const).continuousOn
  have hm : MapsTo (fun y => y + v) V W := fun _ hy => hy.2
  have hs' : V ⊆ W := inter_subset_left
  exact lipschitz_tests hV ((hF.comp ht hm).sub (hF.mono hs'))
    ((hG.comp ht hm).sub (hG.mono hs'))
    (fun _ hd hk h => difference_equation hF hG hw hd hk (h.trans hs') v
      (fun _ hy => (h hy).2)) hψ hc (fun _ hy => ⟨hs hy,hv _ hy⟩)

end Lipschitz

section Manifold

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ D H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ D (fun x : M ↦ TangentSpace I x)]

local instance differenceContinuous : IsContinuousRiemannianBundle D (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := D) (V := fun x : M ↦ TangentSpace I x)

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance differenceBorel : MeasurableSpace D := borel D
local instance differenceIsBorel : BorelSpace D := ⟨rfl⟩

open PLaplace.VolumeTransfer

/-- A single patch for the weak difference equation and the quantitative ellipticity
estimate. Both follow from the smooth-test weak equation and first-order data. -/
theorem regular_difference {x : M} {Ω : Set M} {u : M → ℝ} {f : ℝ → ℝ} {p : ℝ}
    (ho : IsOpen Ω) (hx : x ∈ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : SmoothWeakOn I (TauCeti.riemannianVolume I M) Ω p u f)
    (hf : ContDiffAt ℝ 1 f (u x)) (hp : 1 < p) (hreg : mgradient I u x ≠ 0) :
    let e := extChartAt I x
    let U := u ∘ e.symm
    let d := fderiv ℝ U
    let Y := fun y => flux p (mass I x) (cometric I x) (y,d y)
    let G := fun y => mass I x y * f (U y)
    let μ := (Module.finBasis ℝ D).addHaar
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ∃ A B : NNReal, ∃ W : Set D,
      IsOpen W ∧ e x ∈ W ∧ W ⊆ e.target ∧ ContinuousOn Y W ∧
      LipschitzOnWith A U W ∧ LipschitzOnWith B G W ∧
      (∀ y ∈ W, ContDiffAt ℝ 1 U y ∧ d y ≠ 0) ∧
      (∀ y ∈ W, ∀ t ∈ W,
        ‖Y y - Y t‖ ≤ L * max ‖y - t‖ ‖d y - d t‖ ∧
        c * ‖d y - d t‖ ^ 2 ≤ (d y - d t) (Y y - Y t) +
          L * ‖d y - d t‖ * ‖y - t‖) ∧
      ∀ ψ : D → ℝ, ∀ K : NNReal, LipschitzWith K ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ W → ∀ v : D, (∀ y ∈ tsupport ψ, y + v ∈ W) →
        (∫ y, fderiv ℝ ψ y (Y (y+v) - Y y) ∂μ) =
          ∫ y, (G (y+v) - G y) * ψ y ∂μ := by
  let e := extChartAt I x
  let z := e x
  let U := u ∘ e.symm
  let d := fderiv ℝ U
  let Y := fun y => flux p (mass I x) (cometric I x) (y,d y)
  let G := fun y => mass I x y * f (U y)
  let μ := (Module.finBasis ℝ D).addHaar
  have hux := hu.contMDiffAt (ho.mem_nhds hx)
  obtain ⟨c,L,hc,hL,V,hV,hzV,hest⟩ := regular_flux_patch hux hreg hp
  obtain ⟨T,hT,hzT,ht,hid⟩ := weak_chart ho hx hu hw
  have hU : ContDiffAt ℝ 1 U z := hux.contDiffAt_comp_extChartAt_symm
  have he : U z = u x := congrArg u (e.left_inv (mem_extChartAt_source x))
  have hf' : ContDiffAt ℝ 1 f (U z) := by rwa [he]
  have hG : ContDiffAt ℝ 1 G z := (mass_chart I x).1.mul (hf'.comp z hU)
  obtain ⟨hA,_,hpos,_⟩ := cometric_chart I x
  have hξ : d z ≠ 0 := Normal.chart_scalar_regular x u hreg
  have hF := flux_smooth (mass_chart I x).1 hA (hpos _ hξ) p
  have hpair : ContinuousAt (fun y => (y,d y)) z :=
    continuousAt_id.prodMk (hU.continuousAt_fderiv one_ne_zero)
  obtain ⟨A,P,hP,hUL⟩ := hU.exists_lipschitzOnWith
  obtain ⟨B,Q,hQ,hGL⟩ := hG.exists_lipschitzOnWith
  have hd : ContinuousAt d z := hU.continuousAt_fderiv one_ne_zero
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ V ∧ y ∈ T ∧ ContinuousAt Y y ∧
      y ∈ P ∧ y ∈ Q ∧ ContDiffAt ℝ 1 U y ∧ d y ≠ 0 := by
    filter_upwards [hV.mem_nhds hzV,hT.mem_nhds hzT,
      hpair.tendsto.eventually (hF.eventually (by simp)),hU.eventually (by simp),
      hP,hQ,hd.eventually_ne hξ] with y hy ht' h₁ h₂ hyP hyQ hy'
    refine ⟨hy,ht',?_,hyP,hyQ,h₂,hy'⟩
    exact h₁.continuousAt.comp (f := fun y => (y,d y)) (x := y)
      (continuousAt_id.prodMk (h₂.continuousAt_fderiv one_ne_zero))
  obtain ⟨W,hsub,hW,hz⟩ := _root_.mem_nhds_iff.mp hnear
  have hWT : W ⊆ T := fun _ hy => (hsub hy).2.1
  have hY : ContinuousOn Y W := fun _ hy => (hsub hy).2.2.1.continuousWithinAt
  have hUW : LipschitzOnWith A U W := hUL.mono (fun _ hy => (hsub hy).2.2.2.1)
  have hGW : LipschitzOnWith B G W := hGL.mono (fun _ hy => (hsub hy).2.2.2.2.1)
  refine ⟨c,L,hc,hL,A,B,W,hW,hz,hWT.trans ht,hY,hUW,hGW,
    (fun _ hy => (hsub hy).2.2.2.2.2),?_,?_⟩
  · intro y hy t hty
    exact (hest y (hsub hy).1 t (hsub hty).1).2
  have hid' (ψ : D → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ W) :
      (∫ y, fderiv ℝ ψ y (Y y) ∂μ) = ∫ y, G y * ψ y ∂μ := by
    simp only [G,mul_assoc]
    exact hid ψ hψ (hs.trans hWT)
  intro ψ K hψ hcomp hs v hv
  exact lipschitz_difference hW hY hGW.continuousOn hid' hψ hcomp hs v hv

end Manifold

end PLaplace.Regular
end

/-! # Uniform local L² bound for differences of the coordinate gradient

The compactly supported test is the square of a fixed smooth cutoff times a
first difference of the solution. The zero-order term and the variation of the
chart coefficients are both retained in the estimate.
-/

noncomputable section
namespace PLaplace.Regular
open Set Filter Topology Metric Bundle Manifold TauCeti.Manifold MeasureTheory
open PLaplace.VolumeTransfer
open scoped ContDiff Manifold InnerProductSpace NNReal

private theorem energy_scalar {c L A B H r t a q u b g : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hq : c * t^2 ≤ q + L*t*r) (hu : |u| ≤ A*r)
    (hb : |b| ≤ H * (L * (r+t))) (hg : |g| ≤ B*r) :
    c^2 * (a*t)^2 ≤
      2*c * ((a^2*q + 2*a*u*b) - g*(a*(a*u))) +
        ((L + 2*A*H*L)^2 + 2*c*(2*A*H*L + B*A))*r^2 := by
  have he : c*(a*t)^2 ≤ a^2*q + L*(a*t)*r := by
    have h₁ := mul_le_mul_of_nonneg_left hq (sq_nonneg a)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha ha')
      (show 0 ≤ L*t*r by positivity)
    linarith only [h₁,h₂]
  have hcross : |2*a*u*b| ≤ 2*A*H*L*(r^2 + (a*t)*r) := by
    calc
      _ = 2*a* |u| * |b| := by rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*a)]
      _ ≤ 2*a*(A*r)*(H*(L*(r+t))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hb (abs_nonneg _) (by positivity)
      _ = 2*A*H*L*(a*r^2 + (a*t)*r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_of_le_one_left (sq_nonneg r) ha') le_rfl) (by positivity)
  have hsource : g*(a*(a*u)) ≤ B*A*r^2 := by
    have h : |a*(a*u)| ≤ A*r := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha]
      exact (mul_le_of_le_one_left (show 0 ≤ a* |u| by positivity) ha').trans
        ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hu)
    calc
      _ ≤ |g*(a*(a*u))| := le_abs_self _
      _ = |g| * |a*(a*u)| := abs_mul _ _
      _ ≤ (B*r)*(A*r) := mul_le_mul hg h (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hfinal : c*(a*t)^2 ≤ ((a^2*q + 2*a*u*b) - g*(a*(a*u))) +
      (L+2*A*H*L)*(a*t)*r + (2*A*H*L+B*A)*r^2 := by
    linarith only [he,(abs_le.mp hcross).1,hsource]
  linarith only [mul_le_mul_of_nonneg_left hfinal (show 0 ≤ 2*c by positivity),
    sq_nonneg (c*(a*t) - (L+2*A*H*L)*r)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem compact_test_lipschitz {ψ : E → ℝ} (hs : HasCompactSupport ψ)
    (hψ : ContDiff ℝ 1 ψ) : ∃ K, LipschitzWith K ψ := by
  obtain ⟨C,hC⟩ := hs.isCompact.exists_bound_of_continuousOn
    (hψ.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C.toNNReal,lipschitzWith_of_nnNorm_fderiv_le (hψ.differentiable one_ne_zero) ?_⟩
  intro y
  by_cases hy : y ∈ tsupport ψ
  · exact NNReal.coe_le_coe.mp ((hC y hy).trans (Real.le_coe_toNNReal C))
  simp [fderiv_of_notMem_tsupport _ hy]

omit [FiniteDimensional ℝ E] in
private theorem test_derivative {U η : E → ℝ} {y v : E}
    (hη : DifferentiableAt ℝ η y) (hu : DifferentiableAt ℝ U y)
    (hv : DifferentiableAt ℝ U (y+v)) (w : E) :
    fderiv ℝ (fun z => η z * (η z * (U (z+v) - U z))) y w =
      η y ^ 2 * ((fderiv ℝ U (y+v) - fderiv ℝ U y) w) +
        2 * η y * (U (y+v) - U y) * fderiv ℝ η y w := by
  have h₁ : HasFDerivAt (fun z => U (z+v)) (fderiv ℝ U (y+v)) y :=
    (hasFDerivAt_comp_add_right v).mpr hv.hasFDerivAt
  have h₂ := hη.hasFDerivAt.mul (hη.hasFDerivAt.mul (h₁.sub hu.hasFDerivAt))
  change fderiv ℝ (η * (η * ((fun z => U (z+v)) - U))) y w = _
  rw [h₂.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply,Pi.sub_apply]
  ring

section Energy
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem energy_integral {K S : Set E} {F G J : E → ℝ} {c C r : ℝ}
    (hK : IsCompact K) (hS : S ⊆ K) (hc : 0 < c)
    (hF : ContinuousOn F K) (hG : ContinuousOn G K) (hJ : ContinuousOn J K)
    (hn : ∀ y, 0 ≤ J y)
    (he : (∫ y in K, F y ∂μ) = ∫ y in K, G y ∂μ)
    (h : ∀ y ∈ K, c^2 * J y ≤ 2*c * (F y - G y) + C * r^2) :
    (∫ y in S, J y ∂μ) ≤ μ.real K * C / c^2 * r^2 := by
  have hi : IntegrableOn F K μ := hF.integrableOn_compact hK
  have hj : IntegrableOn G K μ := hG.integrableOn_compact hK
  have hk : IntegrableOn J K μ := hJ.integrableOn_compact hK
  have ha : IntegrableOn (fun y => c^2 * J y) K μ :=
    (continuousOn_const.mul hJ).integrableOn_compact hK
  have hb : IntegrableOn (fun y => 2*c * (F y-G y)) K μ :=
    (continuousOn_const.mul (hF.sub hG)).integrableOn_compact hK
  have hd : IntegrableOn (fun _ => C*r^2) K μ :=
    continuousOn_const.integrableOn_compact hK
  have hle := setIntegral_mono_on ha (hb.add hd) hK.measurableSet h
  change (∫ y in K, c^2 * J y ∂μ) ≤ ∫ y in K, 2*c * (F y-G y) + C*r^2 ∂μ at hle
  rw [integral_const_mul,integral_add hb hd,integral_const_mul,integral_sub hi hj,
    he,sub_self,mul_zero,zero_add,setIntegral_const,smul_eq_mul] at hle
  refine (setIntegral_mono_set hk (Eventually.of_forall hn)
    (show S ≤ᵐ[μ] K from Eventually.of_forall fun _ hy => hS hy)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < c^2),mul_comm,mul_assoc (μ.real K)]
  exact hle

private theorem energy_patch {U G : E → ℝ} {Y : E → E} {z : E} {c L : ℝ}
    {A B : ℝ≥0} {W : Set E} (hc : 0 < c) (hL : 0 < L) (ho : IsOpen W) (hz : z ∈ W)
    (hY : ContinuousOn Y W) (hu : LipschitzOnWith A U W) (hg : LipschitzOnWith B G W)
    (hU : ∀ y ∈ W, ContDiffAt ℝ 1 U y)
    (hco : ∀ y ∈ W, ∀ t ∈ W,
      ‖Y y - Y t‖ ≤ L * max ‖y - t‖ ‖fderiv ℝ U y - fderiv ℝ U t‖ ∧
      c * ‖fderiv ℝ U y - fderiv ℝ U t‖ ^ 2 ≤
        (fderiv ℝ U y - fderiv ℝ U t) (Y y - Y t) +
        L * ‖fderiv ℝ U y - fderiv ℝ U t‖ * ‖y - t‖)
    (hw : ∀ ψ : E → ℝ, ∀ K : ℝ≥0, LipschitzWith K ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ W → ∀ v : E, (∀ y ∈ tsupport ψ, y + v ∈ W) →
        (∫ y, fderiv ℝ ψ y (Y (y+v) - Y y) ∂μ) =
          ∫ y, (G (y+v) - G y) * ψ y ∂μ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ closedBall z (2*r) ⊆ W ∧
      ∀ v : E, ‖v‖ ≤ r → (∫ y in closedBall z r,
        ‖fderiv ℝ U (y+v) - fderiv ℝ U y‖ ^ 2 ∂μ) ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨R,hR,hRW⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  let r := R/4
  have hr : 0 < r := by unfold r; positivity
  let η : ContDiffBump z := ⟨r,2*r,hr,by linarith⟩
  let K := closedBall z (2*r)
  have hk : K ⊆ W := (closedBall_subset_ball (by unfold r; linarith : 2*r < R)).trans hRW
  have hK : IsCompact K := isCompact_closedBall _ _
  have hη : ContDiff ℝ 1 (η : E → ℝ) := η.contDiff
  obtain ⟨H,hH⟩ := hK.exists_bound_of_continuousOn
    (hη.continuous_fderiv one_ne_zero).continuousOn
  have hHp : 0 ≤ H := (norm_nonneg _).trans (hH z (mem_closedBall_self (by positivity)))
  let C := (L + 2*(A:ℝ)*H*L)^2 + 2*c*(2*(A:ℝ)*H*L + (B:ℝ)*(A:ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨r,μ.real K*C/c^2 + 1,hr,
    add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg measureReal_nonneg hC) (sq_nonneg _))
      one_pos,hk,?_⟩
  intro v hv
  have hvK : MapsTo (fun y => y+v) K W := by
    intro y hy
    apply hRW
    apply mem_ball.mpr
    have h₀ := mem_closedBall.mp hy
    have h₁ := dist_triangle (y+v) y z
    rw [dist_eq_norm (y+v) y,add_sub_cancel_left] at h₁
    change dist (y+v) z < R
    unfold r at hv h₀
    linarith
  let ψ := fun y => η y * (η y * (U (y+v) - U y))
  have hηK : tsupport (η : E → ℝ) = K := η.tsupport_eq
  have hψK : tsupport ψ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    rw [← hηK]
    apply subset_tsupport
    intro he
    exact hy (by simp [ψ,he])
  have hψ : ContDiff ℝ 1 ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ K
    · have hd : ContDiffAt ℝ 1 (fun t => U (t+v)) y :=
        (hU (y+v) (hvK hy)).comp (f := fun t => t+v) y (contDiffAt_id.add contDiffAt_const)
      exact hη.contDiffAt.mul (hη.contDiffAt.mul (hd.sub (hU y (hk hy))))
    have hn : y ∉ tsupport ψ := fun h => hy (hψK h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)
  have hcp : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport _) hψK
  obtain ⟨P,hP⟩ := compact_test_lipschitz hcp hψ
  have hw' := hw ψ P hP hcp (hψK.trans hk) v (fun _ hy => hvK (hψK hy))
  let d := fderiv ℝ U
  let F := fun y => fderiv ℝ ψ y (Y (y+v) - Y y)
  let T := fun y => (G (y+v) - G y) * ψ y
  let J := fun y => (η y * ‖d (y+v) - d y‖)^2
  have hs : ContinuousOn (fun y => y+v) K := (continuous_id.add continuous_const).continuousOn
  have hF : ContinuousOn F K := (hψ.continuous_fderiv one_ne_zero).continuousOn.clm_apply
    ((hY.comp hs hvK).sub (hY.mono hk))
  have hG := hg.continuousOn
  have hT : ContinuousOn T K := ((hG.comp hs hvK).sub (hG.mono hk)).mul
    hψ.continuous.continuousOn
  have hd : ContinuousOn d W :=
    fun y hy => ((hU y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hJ : ContinuousOn J K :=
    (hη.continuous.continuousOn.mul ((hd.comp hs hvK).sub (hd.mono hk)).norm).pow 2
  have he : (∫ y in K, F y ∂μ) = ∫ y in K, T y ∂μ := by
    have h₁ (y : E) (hy : y ∉ K) : F y = 0 := by
      have hn : y ∉ tsupport ψ := fun h => hy (hψK h)
      unfold F
      rw [fderiv_of_notMem_tsupport _ hn]
      rfl
    have h₂ (y : E) (hy : y ∉ K) : T y = 0 := by
      have hn : y ∉ tsupport ψ := fun h => hy (hψK h)
      unfold T
      rw [(notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds,Pi.zero_apply,mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
      setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
    exact hw'
  have hpoint (y : E) (hy : y ∈ K) :
      c^2 * J y ≤ 2*c * (F y - T y) + C * ‖v‖^2 := by
    have hy' := hk hy
    have hv' : y+v ∈ W := hvK hy
    obtain ⟨hb,hq⟩ := hco _ hv' _ hy'
    have ha := lipschitzOnWith_iff_norm_sub_le.mp hu hv' hy'
    have hg' := lipschitzOnWith_iff_norm_sub_le.mp hg hv' hy'
    rw [Real.norm_eq_abs,add_sub_cancel_left] at ha hg'
    rw [add_sub_cancel_left] at hb hq
    have hbound : |fderiv ℝ (η : E → ℝ) y (Y (y+v)-Y y)| ≤
        H * (L * (‖v‖ + ‖d (y+v)-d y‖)) := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ (η : E → ℝ) y).le_opNorm _).trans
        (mul_le_mul (hH y hy) (hb.trans ?_) (norm_nonneg _) hHp)
      apply mul_le_mul_of_nonneg_left _ hL.le
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    unfold F ψ
    rw [test_derivative (hη.differentiable one_ne_zero y)
      ((hU y hy').differentiableAt one_ne_zero) ((hU (y+v) hv').differentiableAt one_ne_zero)]
    exact energy_scalar hc hL A.2 B.2 hHp (norm_nonneg _) (norm_nonneg _)
      η.nonneg η.le_one hq ha hbound hg'
  have hS : closedBall z r ⊆ K := closedBall_subset_closedBall (by linarith)
  have hest := energy_integral hK hS hc hF hT hJ (fun _ => sq_nonneg _) he hpoint
  have hm : (∫ y in closedBall z r, ‖fderiv ℝ U (y+v) - fderiv ℝ U y‖ ^ 2 ∂μ) =
      ∫ y in closedBall z r, J y ∂μ := by
    apply setIntegral_congr_fun isClosed_closedBall.measurableSet
    intro y hy
    simp only [J,d,η.one_of_mem_closedBall (show y ∈ closedBall z η.rIn from hy),one_mul]
  rw [hm]
  exact hest.trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (sq_nonneg _))

end Energy

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

attribute [local instance] differenceContinuous differenceBorel differenceIsBorel

/-- Local Caccioppoli estimate for the coordinate gradient of a C¹ weak solution.
The bound is uniform for all sufficiently small translations in arbitrary directions. -/
theorem regular_energy {x : M} {Ω : Set M} {u : M → ℝ} {f : ℝ → ℝ} {p : ℝ}
    (ho : IsOpen Ω) (hx : x ∈ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : SmoothWeakOn I (TauCeti.riemannianVolume I M) Ω p u f)
    (hf : ContDiffAt ℝ 1 f (u x)) (hp : 1 < p) (hreg : mgradient I u x ≠ 0) :
    let e := extChartAt I x
    let U := u ∘ e.symm
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ closedBall (e x) (2*r) ⊆ e.target ∧
      ContinuousOn (fderiv ℝ U) (closedBall (e x) (2*r)) ∧
      ∀ v : E, ‖v‖ ≤ r → (∫ y in closedBall (e x) r,
        ‖fderiv ℝ U (y+v) - fderiv ℝ U y‖ ^ 2 ∂μ) ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨c,L,hc,hL,A,B,W,hW,hz,ht,hY,hU,hG,hD,hco,he⟩ :=
    regular_difference ho hx hu hw hf hp hreg
  obtain ⟨r,C,hr,hC,hK,hest⟩ :=
    energy_patch hc hL hW hz hY hU hG (fun y hy => (hD y hy).1) hco he
  refine ⟨r,C,hr,hC,hK.trans ht,?_,hest⟩
  exact fun y hy => ((hD y (hK hy)).1.continuousAt_fderiv one_ne_zero).continuousWithinAt

end PLaplace.Regular
end
