module

public import RigidityRadial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.IntrinsicDerivative
public import DifferentialGeometry.Geometry.Exponential.Variation.BranchHessian

/-! # The polar metric from the Hessian equation -/

@[expose] public section

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.Rigidity
open Set Filter Topology Bundle Manifold TauCeti.Manifold MeasureTheory
open DifferentialGeometry.Geometry.Connection PLaplace.VolumeTransfer PLaplace.Normal
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open PLaplace.Flux
open scoped ContDiff Manifold InnerProductSpace ENNReal


/-- Every tangent vector to the unit sphere is represented by a smooth
direction curve. Thus testing the angular form on curves misses no direction. -/
theorem round_curve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : E} (hu : ‖u‖ = 1) (hw : ⟪u,w⟫_ℝ = 0) :
    ∃ θ : ℝ → E, ContDiff ℝ ∞ θ ∧ (∀ s, ‖θ s‖ = 1) ∧ θ 0 = u ∧ deriv θ 0 = w := by
  by_cases h : w = 0
  · exact ⟨fun _ => u,contDiff_const,fun _ => hu,rfl,(deriv_const _ _).trans h.symm⟩
  let a := ‖w‖
  let z := a⁻¹ • w
  have ha : 0 < a := norm_pos_iff.mpr h
  have hz : ‖z‖ = 1 := by
    rw [show z = a⁻¹ • w from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ ha.ne'
  have hp : ⟪u,z⟫_ℝ = 0 := by rw [show z = a⁻¹ • w from rfl,real_inner_smul_right,hw,mul_zero]
  let θ := fun s : ℝ => Real.cos (a*s) • u + Real.sin (a*s) • z
  have hc : ContDiff ℝ ∞ (fun s : ℝ => a*s) := contDiff_const.mul contDiff_id
  refine ⟨θ,(hc.cos.smul contDiff_const).add (hc.sin.smul contDiff_const),?_,?_,?_⟩
  · intro s
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold θ
    rw [norm_add_sq_real,norm_smul,norm_smul,hu,hz,mul_one,mul_one,Real.norm_eq_abs,
      Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,hp,
      mul_zero,mul_zero,mul_zero,add_zero,Real.cos_sq_add_sin_sq,one_pow]
  · simp [θ]
  · have hd : HasDerivAt (fun s : ℝ => a*s) a 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul a
    have hd' := (hd.cos.smul_const u).fun_add (hd.sin.smul_const z)
    simpa only [mul_zero,Real.sin_zero,neg_zero,zero_mul,zero_smul,
      Real.cos_zero,one_mul,zero_add,z,smul_inv_smul₀ ha.ne'] using hd'.deriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {v : M → ℝ} {K : ℝ} {o : M}
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- The angular variation field comes from differentiating the map, so
the commutation used here is intrinsic to a two-parameter family. -/
theorem angular_ode (F : ℝ → ℝ → M)
    (hF : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) I ∞ (fun p : ℝ × ℝ => F p.1 p.2))
    {t : ℝ} (ht : ∀ s, v (F s t) = t)
    (hr : ∀ s, curveVelocity I (F s) t = mgradient I v (F s t))
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v (F 0 t)) (hs : System I K v (F 0 t)) :
    let J := fun r => curveVelocity I (fun s => F s r) 0
    ⟪curveVelocity I (F 0) t,J t⟫_ℝ = 0 ∧
      HasDerivAt (fun r => ‖J r‖^2) (2 * (C K t / S K t) * ‖J t‖^2) t := by
  let η := fun s => F s t
  simp only [curveVelocity_apply] at hr ⊢
  let J := fun r => mfderiv 𝓘(ℝ) I (fun s => F s r) 0 (1:ℝ)
  have h₁ : ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) ∞ (fun s : ℝ => (s,t)) :=
    contMDiff_id.prodMk contMDiff_const
  have h₂ : ContMDiff 𝓘(ℝ) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) ∞ (fun r : ℝ => ((0:ℝ),r)) :=
    contMDiff_const.prodMk contMDiff_id
  have he : ContMDiff 𝓘(ℝ) I ∞ η := hF.comp h₁
  have hg : ContMDiff 𝓘(ℝ) I ∞ (F 0) := hF.comp h₂
  have hd := hasDerivAt_comp_curve (γ := η) (t := 0) (hv.mdifferentiableAt (by norm_num))
    (hasMFDerivAt_curveVelocity ((he 0).mdifferentiableAt (by simp)))
  rw [curveVelocity_apply] at hd
  have hz : mvfderiv I v (F 0 t) (J t) = 0 :=
    hd.unique ((hasDerivAt_const 0 t).congr_of_eventuallyEq (Eventually.of_forall ht))
  refine ⟨by rw [hr,inner_mgradient]; exact hz,?_⟩
  have : IsManifold I (1+1) M := by rw [one_add_one_eq_two]; infer_instance
  have hv' : ContMDiffAt I 𝓘(ℝ) (1+1) v (F 0 t) := by rwa [one_add_one_eq_two]
  have hx := (contMDiffAt_mgradient (n := 1) hv').mdifferentiableAt one_ne_zero
  let g := bundleMetric I M
  have hvar : Coordinates.IsSmoothVariation (I := I) F := hF.of_le (by simp)
  have hcom : covDerivAlong g η (fun s => mfderiv 𝓘(ℝ) I (F s) t (1:ℝ)) 0 =
      covDerivAlong g (F 0) J t := commute_ds_dt_intrinsic g F hvar t
  have hcov := Covariant.covDerivAlong_eq_leviCivita_of_eventuallyEq g η 0
    ((he 0).of_le (by simp)) (X := mgradient I v)
    (V := fun s => mfderiv 𝓘(ℝ) I (F s) t (1:ℝ)) hx (Eventually.of_forall hr)
  have hdot : ⟪covDerivAlong g (F 0) J t,J t⟫_ℝ =
      C K t / S K t * ‖J t‖^2 := by
    rw [← hcom,hcov]
    let W := FiberBundle.extend E (J t)
    have hw : W (F 0 t) = J t := by simp [W]
    have hh := hs.2 W (J t)
    change ⟪leviCivitaConnection g (mgradient I v) (F 0 t) (W (F 0 t)),J t⟫_ℝ = _ at hh
    rw [hw,ht,hz,zero_mul,sub_zero,real_inner_self_eq_norm_sq] at hh
    exact hh
  have hmd := variationField_chartRep_differentiableAt F hvar t
  have hm := metric_compat_hasDerivAt_inner (by simp : 1 ≤ (∞ : WithTop ℕ∞))
    g (F 0) J J t hg hmd hmd
  simp only [g,bundleMetric_inner,real_inner_self_eq_norm_sq] at hm
  refine hm.congr_deriv ?_
  rw [← real_inner_comm (J t),hdot]
  ring

/-- The initial quadratic form is recovered by differentiation at the
pole, without assuming its value as a datum of the equation. -/
theorem recover_metric {G : ℝ → ℝ} {a : ℝ} (hk : 0 < K)
    (hd : ∀ t > 0, HasDerivAt G (2 * (C K t / S K t) * G t) t)
    (hl : Tendsto (fun t => G t / t^2) (𝓝[>] 0) (𝓝 a))
    {t : ℝ} (ht : 0 < t) : G t = S K t ^ 2 * a := by
  let H := fun t => G t / S K t ^ 2
  have h (s : ℝ) (hs : 0 < s) : HasDerivAt H 0 s := by
    have hpos := s_pos hk hs
    refine ((hd s hs).div ((s_deriv hk s).pow 2) (by rw [Pi.pow_apply]; positivity)).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hc (s : ℝ) (hs : 0 < s) : H t = H s :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (h r hr).differentiableAt.differentiableWithinAt)
      (fun _ hr => (h _ hr).deriv) ht hs
  have hS : Tendsto (fun t => S K t / t) (𝓝[>] 0) (𝓝 1) := by
    have hder := hasDerivAt_iff_tendsto_slope.mp (s_deriv hk 0)
    simpa only [slope_fun_def_field,show S K 0 = 0 by simp [S],sub_zero,
      show C K 0 = 1 by simp [C]] using hder.mono_left (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hx => (show (0:ℝ) < _ from hx).ne'))
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 a) := by
    have hd' := hl.div (hS.pow 2) (by norm_num)
    rw [one_pow,div_one] at hd'
    apply hd'.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsp : 0 < s := hs
    have hp := s_pos hk hsp
    change (G s / s^2) / (S K s / s)^2 = G s / S K s ^2
    field_simp
  have he : H t = a := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono hc)) hlim
  exact (div_eq_iff (pow_ne_zero 2 (s_pos hk ht).ne')).mp he |>.trans (mul_comm _ _)

open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Comparison.Volume.Segment
open PLaplace.PolarIntegral

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

variable (I) in
/-- The exponential in an orthonormal frame at the pole. -/
def polar (o : M) : E → M := normalExp (bundleMetric I M) bundleMetric_isMetricNorm o

theorem polar_smooth : ContMDiff 𝓘(ℝ,E) I ∞ (polar I o) := by
  let g := bundleMetric I M
  let L : E ≃L[ℝ] E := normalFrame g o
  have hL : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L :=
    contMDiff_iff_contDiff.mpr L.contDiff
  exact (Exponential.Intrinsic.intrinsicFiber_smooth g bundleMetric_isMetricNorm o).comp hL

@[simp] theorem polar_zero : polar I o 0 = o := by
  have h := normalExp_smul (bundleMetric I M) bundleMetric_isMetricNorm o (0:E) 0
  rw [zero_smul,intrinsicGeodesic_zero] at h
  exact h

theorem polar_at_origin (w : E) : ‖mfderiv 𝓘(ℝ,E) I (polar I o) 0 w‖ = ‖w‖ := by
  let g := bundleMetric I M
  have hg := bundleMetric_isMetricNorm (I := I) (M := M)
  let L : E ≃L[ℝ] E := normalFrame g o
  let A := fun z : E => expMapIntrinsic g hg o (show TangentSpace I o from z)
  have hA : ContMDiff 𝓘(ℝ,E) I ∞ A := Exponential.Intrinsic.intrinsicFiber_smooth g hg o
  have hL : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L := contMDiff_iff_contDiff.mpr L.contDiff
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have he : (mfderiv 𝓘(ℝ,E) I (polar I o) 0 w : E) = L w := by
    change (mfderiv 𝓘(ℝ,E) I (A ∘ L) 0 w : E) = L w
    have hcomp := mfderiv_comp_apply (f := L) (g := A) (x := (0:E))
      (hA.mdifferentiableAt (by simp)) (hL.mdifferentiableAt (by simp)) w
    erw [hcomp,map_zero,
      mfderiv_eq_fderiv,L.hasFDerivAt.fderiv]
    have h := Exponential.Smoothness.AtZero.mfderiv_expMapIntrinsic_at_zero g hg o
    change mfderiv 𝓘(ℝ,E) I A 0 = _ at h
    rw [h]
    rfl
  refine (TauCeti.norm_tangentSpace_congr (I := I) (polar_zero (I := I) (o := o))
    (v := (show TangentSpace I o from L w)) he).trans ?_
  rw [norm_eq_sqrt_real_inner,hg.inner_eq]
  exact normalFrame_sqrt g o w

/-- The expression t⁻²gₜ converges to the round form for any smooth
curve of directions. The ambient norm is taken in the fixed model space. -/
theorem angular_limit {θ : ℝ → E} (hθ : ContDiff ℝ ∞ θ) :
    let F := fun (s t : ℝ) => polar I o (t • θ s)
    Tendsto (fun t => ‖curveVelocity I (fun s => F s t) 0‖^2 / t^2)
      (𝓝[>] 0) (𝓝 (‖deriv θ 0‖^2)) := by
  have ha := polar_smooth (I := I) (o := o)
  have hc : Continuous (fun z : E × E => ‖mfderiv 𝓘(ℝ,E) I (polar I o) z.1 z.2‖) := by
    simpa only [univ_prod_univ,continuousOn_univ] using
      ha.contMDiffOn.continuousOn_norm_mfderiv_apply (by simp) isOpen_univ
  have hc' : Continuous (fun t : ℝ => ‖mfderiv 𝓘(ℝ,E) I (polar I o) (t • θ 0) (deriv θ 0)‖^2) :=
    (hc.comp (((show Continuous (fun t : ℝ => t) from continuous_id).smul
      (continuous_const (y := θ 0))).prodMk (continuous_const (y := deriv θ 0)))).pow 2
  have hl := hc'.continuousAt (x := (0:ℝ)) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  change Tendsto _ _ (𝓝 (‖mfderiv 𝓘(ℝ,E) I (polar I o) ((0:ℝ) • θ 0) (deriv θ 0)‖^2)) at hl
  erw [zero_smul,polar_at_origin] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  let B := fun s : ℝ => t • θ s
  have hd : HasDerivAt B (t • deriv θ 0) 0 :=
    ((hθ.differentiable (by simp)) 0).hasDerivAt.const_smul t
  have hB : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ,E) B 0 :=
    mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt
  have he : (mfderiv 𝓘(ℝ) 𝓘(ℝ,E) B 0 (1:ℝ) : E) = t • deriv θ 0 := by
    erw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv]
    exact one_smul ℝ (t • deriv θ 0)
  let d : TangentSpace 𝓘(ℝ,E) (B 0) := deriv θ 0
  have he' : mfderiv 𝓘(ℝ) 𝓘(ℝ,E) B 0 (1:ℝ) = t • d := he
  rw [curveVelocity_apply]
  change ‖mfderiv 𝓘(ℝ,E) I (polar I o) (B 0) d‖^2 =
    ‖mfderiv 𝓘(ℝ) I (polar I o ∘ B) 0 (1:ℝ)‖^2 / t^2
  have hcomp := mfderiv_comp_apply (f := B) (g := polar I o) (x := (0:ℝ))
    (ha.mdifferentiableAt (by simp)) hB (1:ℝ)
  erw [hcomp,he',map_smul,norm_smul,Real.norm_of_nonneg hp.le,mul_pow]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne')).symm

/-- In every smooth unit-direction variation, the metric has no radial
cross term and the angular part is exactly S_K(t)² times the round metric. -/
theorem angular_metric (hk : 0 < K)
    (hv : ∀ x, v x = dist o x)
    (hs : ∀ y, y ≠ o → ContMDiffAt I 𝓘(ℝ) 2 v y ∧ System I K v y)
    {θ : ℝ → E} (hθ : ContDiff ℝ ∞ θ) (hunit : ∀ s, ‖θ s‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    let F := fun (s t : ℝ) => polar I o (t • θ s)
    let J := fun r => curveVelocity I (fun s => F s r) 0
    ‖curveVelocity I (F 0) t‖ = 1 ∧ ⟪curveVelocity I (F 0) t,J t⟫_ℝ = 0 ∧
      ‖J t‖^2 = S K t ^ 2 * ‖deriv θ 0‖^2 := by
  let F := fun (s t : ℝ) => polar I o (t • θ s)
  let J := fun r => curveVelocity I (fun s => F s r) 0
  have hθ' : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ θ := contMDiff_iff_contDiff.mpr hθ
  have hL : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) ∞
      (fun p : ℝ × ℝ => p.2 • θ p.1) := contMDiff_snd.smul (hθ'.comp contMDiff_fst)
  have hF : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) I ∞ (fun p : ℝ × ℝ => F p.1 p.2) :=
    (polar_smooth (I := I) (o := o)).comp hL
  let g := bundleMetric I M
  have hg := bundleMetric_isMetricNorm (I := I) (M := M)
  have hh (s r : ℝ) (hr : 0 < r) : v (F s r) = r ∧ dist o (F s r) = r ∧
      curveVelocity I (F s) r = mgradient I v (F s r) := by
    let ξ : TangentSpace I o := normalFrame g o (θ s)
    have hξ : ‖ξ‖ = 1 := by
      rw [norm_eq_sqrt_real_inner,hg.inner_eq]
      exact (normalFrame_sqrt g o (θ s)).trans (hunit s)
    have he : F s = ray I o ξ := funext (normalExp_smul g hg o (θ s))
    rw [he]
    exact radial_velocity hk hv hs hξ hr
  have hr' (r : ℝ) (hr : 0 < r) : F 0 r ≠ o :=
    (dist_pos.mp (hr.trans_eq (hh 0 r hr).2.1.symm)).symm
  have hode (r : ℝ) (hr : 0 < r) := angular_ode F hF (fun s => (hh s r hr).1)
    (fun s => (hh s r hr).2.2) (hs _ (hr' r hr)).1 (hs _ (hr' r hr)).2
  refine ⟨?_,(hode t ht).1,recover_metric (G := fun r => ‖J r‖^2) hk
    (fun r hr => (hode r hr).2) (angular_limit (I := I) (o := o) hθ) ht⟩
  rw [(hh 0 t ht).2.2]
  exact (hs _ (hr' t ht)).2.1

variable [ConnectedSpace M]

/-- Every vector lies in the interior of the minimizing domain: twice
the vector is still minimizing. Thus the exponential is injective and
has no conjugate vector. Hopf--Rinow supplies surjectivity. -/
theorem global_polar (hk : 0 < K)
    (hv : ∀ x, v x = dist o x)
    (hs : ∀ y, y ≠ o → ContMDiffAt I 𝓘(ℝ) 2 v y ∧ System I K v y) :
    (∃ e : Diffeomorph 𝓘(ℝ,E) I E M ∞, ⇑e = polar I o) ∧
      ∀ z, v (polar I o z) = ‖z‖ := by
  let g := bundleMetric I M
  have hg := bundleMetric_isMetricNorm (I := I) (M := M)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let A := fun z : E => expMapIntrinsic g hg o (show TangentSpace I o from z)
  have hd (u : TangentSpace I o) : dist o (A u) = ‖u‖ := by
    by_cases hu : u = 0
    · subst u
      have h0 : A 0 = o := by
        have h := intrinsicGeodesic_smul g hg o (0:TangentSpace I o) 0
        rw [zero_smul,intrinsicGeodesic_zero] at h
        exact h
      erw [h0,dist_self,norm_zero]
    have hu' := norm_pos_iff.mpr hu
    let ξ := ‖u‖⁻¹ • u
    have hξ : ‖ξ‖ = 1 := by
      unfold ξ
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hu'.ne']
    have he : A u = ray I o ξ ‖u‖ := by
      have h := intrinsicGeodesic_smul g hg o ξ ‖u‖
      rw [show ‖u‖ • ξ = u from smul_inv_smul₀ hu'.ne' u] at h
      exact h
    rw [he]
    exact (radial_velocity hk hv hs hξ hu').2.1
  have hD (u : TangentSpace I o) : u ∈ Domain.SegmentDom g hg o := by
    rw [Domain.mem_segmentDom,← IsRiemannianManifold.out,edist_dist,
      ENNReal.toReal_ofReal dist_nonneg,← hg.inner_eq,← norm_eq_sqrt_real_inner]
    exact (hd u).symm
  have hInt (u : TangentSpace I o) : u ∈ Domain.SegmentInt g hg o :=
    ⟨2,by norm_num,hD _⟩
  have hb : Function.Bijective A := by
    constructor
    · intro x y heq
      exact Domain.exp_inj_segmentInt g hg o (hInt x) (hInt y) heq
    intro y
    by_cases hy : o = y
    · exact ⟨0,(dist_eq_zero.mp ((hd 0).trans norm_zero)).symm.trans hy⟩
    obtain ⟨ξ,_,he⟩ := minimizing_ray I hy
    exact ⟨dist o y • (ξ : E),(intrinsicGeodesic_smul g hg o ξ _).trans he⟩
  obtain ⟨B,hBA,hAB⟩ := Function.bijective_iff_has_inverse.mp hb
  have hA : ContMDiff 𝓘(ℝ,E) I ∞ A := Exponential.Intrinsic.intrinsicFiber_smooth g hg o
  have hB : ContMDiff I 𝓘(ℝ,E) ∞ B := by
    intro y
    have hnc := Domain.segmentInt_no_conj g hg (hInt (B y))
    obtain ⟨b,hsource⟩ := Exponential.Inverse.branch_of_not_conj g hg (u := B y) hnc
    have hmem : y ∈ b.hom.target := by
      have he : A (B y) = b.hom (B y) := b.hom_eq hsource
      rw [← hAB y,he]
      exact b.hom.map_source hsource
    apply (b.hom.symm.contMDiffOn.contMDiffAt (b.hom.open_target.mem_nhds hmem)).congr_of_eventuallyEq
    filter_upwards [b.hom.open_target.mem_nhds hmem] with z hz
    apply hb.1
    rw [hAB z]
    exact ((b.hom_eq (b.hom.map_target hz)).trans (b.hom.right_inv hz)).symm
  let e : Diffeomorph 𝓘(ℝ,E) I E M ∞ := {
    toFun := A, invFun := B, left_inv := hBA, right_inv := hAB,
    contMDiff_toFun := hA, contMDiff_invFun := hB }
  let L : E ≃L[ℝ] E := normalFrame g o
  refine ⟨⟨L.toDiffeomorph.trans e,rfl⟩,?_⟩
  intro z
  rw [hv]
  have h := hd (L z)
  erw [norm_eq_sqrt_real_inner,hg.inner_eq] at h
  exact h.trans (normalFrame_sqrt g o z)

end PLaplace.Rigidity
end

noncomputable section
namespace PLaplace.Rigidity
open Set Filter Topology Bundle Manifold TauCeti.Manifold MeasureTheory
open PLaplace.Flux
open scoped ContDiff Manifold InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]

/-- Proposition 4.7 in geodesic polar form. The map is a global smooth
diffeomorphism from the model vector space. The three metric identities
are the coefficients of dt² + S_K(t)² g_sphere on all angular curves. -/
theorem proposition47 {u v : M → ℝ} {m : ℕ} {K p : ℝ} {f U Y : ℝ → ℝ}
    (hn : 2 ≤ Module.finrank ℝ E) (hk : 0 < K) (hr : Radial m p (S K) f U Y)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hv : Continuous v) (hnn : ∀ x, 0 ≤ v x)
    (hprof : u = U ∘ v) {a : M} (ha : mgradient I u a ≠ 0)
    (hs : ∀ x ∈ connectedComponentIn {y | mgradient I u y ≠ 0} a,
      ContMDiffAt I 𝓘(ℝ) 2 v x ∧ 0 < v x ∧ System I K v x) :
    ∃ o, ∃ e : Diffeomorph 𝓘(ℝ,E) I E M ∞, e 0 = o ∧
      connectedComponentIn {y | mgradient I u y ≠ 0} a = {o}ᶜ ∧
      (∀ x, v x = dist o x) ∧ (∀ x, u x = U (dist o x)) ∧
      (∀ z, v (e z) = ‖z‖) ∧
      (∀ w, ‖mfderiv 𝓘(ℝ,E) I e 0 w‖ = ‖w‖) ∧
      ∀ θ : ℝ → E, ContDiff ℝ ∞ θ → (∀ s, ‖θ s‖ = 1) → ∀ t : ℝ, 0 < t →
        let F := fun (s r : ℝ) => e (r • θ s)
        let J := fun r => curveVelocity I (fun s => F s r) 0
        ‖curveVelocity I (F 0) t‖ = 1 ∧ ⟪curveVelocity I (F 0) t,J t⟫_ℝ = 0 ∧
          ‖J t‖^2 = S K t ^ 2 * ‖deriv θ 0‖^2 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨o,hO,hd,hU⟩ := single_pole hn hk hr hu hv hnn hprof ha hs
  have hsys (x : M) (hx : x ≠ o) : ContMDiffAt I 𝓘(ℝ) 2 v x ∧ System I K v x := by
    obtain ⟨hreg,_,hs'⟩ := hs x (by rw [hO]; exact hx)
    exact ⟨hreg,hs'⟩
  obtain ⟨⟨e,he⟩,hlen⟩ := global_polar hk hd hsys
  refine ⟨o,e,?_,hO,hd,hU,?_,?_,?_⟩
  · rw [he,polar_zero]
  · rw [he]
    exact hlen
  · rw [he]
    intro w
    rw [norm_tangentSpace_vectorSpace (v := w)]
    exact polar_at_origin (I := I) (o := o) (w : E)
  · rw [he]
    exact fun _ hθ hunit _ ht => angular_metric hk hd hsys hθ hunit ht

end PLaplace.Rigidity
end
