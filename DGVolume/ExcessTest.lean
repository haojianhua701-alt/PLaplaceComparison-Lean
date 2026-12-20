module

public import WeakRay
public import VolumeSpectral

@[expose] public section

/-!
# A positive excess test for weak comparison on a ball

We use the square of the positive part. It is differentiable at contact,
and the strict inequality on the boundary makes its zero extension a
compactly supported test. The comparison of the two radial fluxes uses
only the upper bound one for the norm of the distance gradient.
-/

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Set Filter MeasureTheory Topology Metric TauCeti.Manifold PLaplace.Intrinsic
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace

variable {R p b δ : ℝ} {J v : ℝ → ℝ}

/-- Extend the velocity by constants on both sides before integrating.
Consequently the barrier has a differentiable representative even at zero. -/
theorem extend_primitive (hR : 0 < R) (hv : ContinuousOn v (Icc 0 R))
    (hJ : ∀ t ∈ Icc 0 R, J t = ∫ x in (0:ℝ)..t, v x) :
    ∃ A : ℝ → ℝ, ContDiff ℝ 1 A ∧ EqOn J A (Icc 0 R) ∧
      ∀ t ∈ Icc 0 R, HasDerivAt A (v t) t := by
  let g := fun t : ℝ => v (min (max t 0) R)
  have hg : Continuous g :=
    hv.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      (fun _ => ⟨le_min (le_max_right _ _) hR.le,min_le_right _ _⟩)
  have he : EqOn g v (Icc 0 R) := fun t ht => by
    simp only [g,max_eq_left ht.1,min_eq_left ht.2]
  let A := fun t : ℝ => ∫ x in (0:ℝ)..t, g x
  have hd (t : ℝ) : HasDerivAt A (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  refine ⟨A,contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,?_⟩,?_,?_⟩
  · rwa [show deriv A = g from funext fun t => (hd t).deriv]
  · intro t ht
    rw [hJ t ht]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact he.symm.mono (Icc_subset_Icc_right ht.2)
  intro t ht
  rw [← he ht]
  exact hd t

section MetricBall

variable {M : Type*} [MetricSpace M] {u : M → ℝ}

def excess (o : M) (b δ : ℝ) (J : ℝ → ℝ) (u : M → ℝ) (x : M) : ℝ :=
  max (b - δ * J (dist x o) - u x) 0

def excessTest (o : M) (R b δ : ℝ) (J : ℝ → ℝ) (u : M → ℝ) : M → ℝ :=
  (ball o R).indicator (fun x => excess o b δ J u x ^ 2)

theorem continuousOn_excess (o : M) (b δ : ℝ) (hJ : ContinuousOn J (Icc 0 R))
    (hu : ContinuousOn u (closedBall o R)) :
    ContinuousOn (excess o b δ J u) (closedBall o R) := by
  have hr : ContinuousOn (fun x => J (dist x o)) (closedBall o R) :=
    hJ.comp ((LipschitzWith.dist_left o).continuous.continuousOn)
      (fun _ hx => ⟨dist_nonneg,mem_closedBall.mp hx⟩)
  exact ((continuousOn_const.sub (continuousOn_const.mul hr)).sub hu).sup continuousOn_const

theorem excessTest_congr (o : M) (R b δ : ℝ) (u : M → ℝ)
    {A : ℝ → ℝ} (he : EqOn J A (Icc 0 R)) :
    excessTest o R b δ J u = excessTest o R b δ A u := by
  funext x
  unfold excessTest
  by_cases hx : x ∈ ball o R
  · rw [indicator_of_mem hx,indicator_of_mem hx,excess,excess,
      he (show dist x o ∈ Icc 0 R from ⟨dist_nonneg,(mem_ball.mp hx).le⟩)]
  rw [indicator_of_notMem hx,indicator_of_notMem hx]

theorem excessTest_support (o : M) (hJ : Continuous J)
    (hu : ∀ x ∈ sphere o R, ContinuousAt u x)
    (hb : ∀ x ∈ sphere o R, b < δ * J R + u x) :
    tsupport (excessTest o R b δ J u) ⊆ ball o R := by
  intro x hx
  by_contra ho
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  rcases (le_of_not_gt (mt mem_ball.mpr ho)).eq_or_lt with he | ht
  · have hxR : x ∈ sphere o R := mem_sphere.mpr he.symm
    have hlt : b < δ * J (dist x o) + u x := by rw [← he]; exact hb x hxR
    have hcont : ContinuousAt (fun y => δ * J (dist y o) + u y) x :=
      (continuousAt_const.mul (hJ.continuousAt.comp
        (LipschitzWith.dist_left o).continuous.continuousAt)).add (hu x hxR)
    filter_upwards [hcont.eventually (lt_mem_nhds hlt)] with y hy
    have hn : b - δ * J (dist y o) - u y ≤ 0 :=
      sub_nonpos.mpr (sub_le_iff_le_add'.mpr (le_of_lt hy))
    by_cases h : y ∈ ball o R
    · simp [excessTest,indicator_of_mem h,excess,max_eq_right hn]
    simp [excessTest,indicator_of_notMem h]
  filter_upwards [((LipschitzWith.dist_left o).continuous.continuousAt
    (x := x)).eventually (lt_mem_nhds ht)] with y hy
  have h : y ∉ ball o R := mt mem_ball.mp (not_lt.mpr (le_of_lt hy))
  simp [excessTest,indicator_of_notMem h]

end MetricBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {u : M → ℝ} {f : ℝ → ℝ} {Ω : Set M}

variable (I) in
def excessFlux (o : M) (p b δ : ℝ) (J v : ℝ → ℝ) (u : M → ℝ) (x : M) : ℝ :=
  2 * excess o b δ J u x * v (dist x o) ^ (p-1) *
    (δ * v (dist x o) - ‖mgradient I u x‖)

theorem continuousOn_excessFlux (o : M) (b δ : ℝ) (hp : 1 < p)
    (hJ : ContinuousOn J (Icc 0 R)) (hv : ContinuousOn v (Icc 0 R))
    (hu : ContinuousOn u (closedBall o R))
    (hx : ContinuousOn (fun x => ‖mgradient I u x‖) (closedBall o R)) :
    ContinuousOn (excessFlux I o p b δ J v u) (closedBall o R) := by
  have hr : ContinuousOn (fun x => v (dist x o)) (closedBall o R) :=
    hv.comp ((LipschitzWith.dist_left o).continuous.continuousOn)
      (fun _ hx => ⟨dist_nonneg,mem_closedBall.mp hx⟩)
  exact ((continuousOn_const.mul (continuousOn_excess o b δ hJ hu)).mul
    (hr.rpow_const (fun _ _ => Or.inr (sub_pos.mpr hp).le))).mul
      ((continuousOn_const.mul hr).sub hx)

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem continuousOn_norm_mgradient (hΩ : IsOpen Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) :
    ContinuousOn (fun x => ‖mgradient I u x‖) Ω := by
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  intro x hx
  have hd := contMDiffAt_mgradient (I := I) (f := u) (x := x) (n := 0)
    (by rw [zero_add]; exact hu.contMDiffAt (hΩ.mem_nhds hx))
  have hi : ContMDiffAt I 𝓘(ℝ) 0 (fun y => inner ℝ (mgradient I u y) (mgradient I u y)) x := by
    exact ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hd hd
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
    hi.continuousAt.sqrt.continuousWithinAt (s := Ω)

variable [IsRiemannianManifold I M]

omit [FiniteDimensional ℝ E] in
private theorem test_ball_of_smooth (o : M) (hA : ContDiff ℝ 1 J)
    (hΩ : IsOpen Ω) (hs : closedBall o R ⊆ Ω)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hc : IsCompact (closedBall o R))
    (hb : ∀ x ∈ sphere o R, b < δ * J R + u x) :
    Test I (ball o R) (excessTest o R b δ J u) := by
  have hsupp := excessTest_support o hA.continuous
    (fun x hx => hu.continuousOn.continuousAt
      (hΩ.mem_nhds (hs (sphere_subset_closedBall hx)))) hb
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) (hsupp.trans ball_subset_closedBall),
    hsupp,?_⟩
  intro g z hz hg
  obtain ⟨r,hr,C,hC⟩ :=
    TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hg
  have hr' := (LipschitzWith.dist_left o).comp_lipschitzOnWith hC
  have hu' : ContDiffAt ℝ 1 (u ∘ g) z :=
    contMDiffAt_iff_contDiffAt.mp ((hu.contMDiffAt
      (hΩ.mem_nhds (hs (ball_subset_closedBall hz)))).comp z hg)
  obtain ⟨B,s,hs',hB⟩ := hu'.exists_lipschitzOnWith
  let G := fun y => (dist (g y) o, u (g y))
  have hG : LipschitzOnWith (max (1*C) B) G (ball z r ∩ s) :=
    (hr'.mono inter_subset_left).prodMk (hB.mono inter_subset_right)
  let F := fun t : ℝ × ℝ => (max (b - δ * J t.1 - t.2) 0)^2
  have hA' : ContDiff ℝ 1 (fun t : ℝ × ℝ => b - δ * J t.1 - t.2) :=
    (contDiff_const.sub (contDiff_const.mul (hA.comp contDiff_fst))).sub contDiff_snd
  have hsq : ContDiff ℝ 1 (fun t : ℝ => t^2) := contDiff_id.pow 2
  have hF : LocallyLipschitz F := hsq.locallyLipschitz.comp (hA'.locallyLipschitz.max_const 0)
  obtain ⟨K,T,hT,hK⟩ := hF (G z)
  have ht := inter_mem (ball_mem_nhds z hr) hs'
  have ht' := inter_mem ht ((hG.continuousOn.continuousAt ht).preimage_mem_nhds hT)
  have hl := hK.comp (hG.mono (inter_subset_left (t := G ⁻¹' T))) (fun _ h => h.2)
  refine ⟨K * max (1*C) B,_,inter_mem ht'
    (hg.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz)),?_⟩
  intro x hx y hy
  have hrw (a : E) (ha : g a ∈ ball o R) : (excessTest o R b δ J u ∘ g) a = F (G a) :=
    indicator_of_mem ha (fun x => excess o b δ J u x ^ 2)
  rw [hrw x hx.2,hrw y hy.2]
  exact hl hx.1 hy.1

omit [FiniteDimensional ℝ E] in
theorem excess_test_mem (o : M) (hR : 0 < R)
    (hΩ : IsOpen Ω) (hs : closedBall o R ⊆ Ω)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hc : IsCompact (closedBall o R))
    (hv : ContinuousOn v (Icc 0 R))
    (hJ : ∀ t ∈ Icc 0 R, J t = ∫ x in (0:ℝ)..t, v x)
    (hb : ∀ x ∈ sphere o R, b < δ * J R + u x) :
    Test I (ball o R) (excessTest o R b δ J u) := by
  obtain ⟨A,hA,he,_⟩ := extend_primitive hR hv hJ
  rw [excessTest_congr o R b δ u he]
  exact test_ball_of_smooth o hA hΩ hs hu hc
    (fun x hx => by rw [← he (right_mem_Icc.mpr hR.le)]; exact hb x hx)

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {ν : Measure M}

omit [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [BorelSpace M] [LindelofSpace M] in
theorem WeakOn.mono {U : Set M} (hw : WeakOn I ν Ω p u f)
    (hU : U ⊆ Ω) : WeakOn I ν U p u f := by
  intro φ hφ
  have ht : Test I Ω φ := by
    refine ⟨hφ.1,hφ.2.1.trans hU,?_⟩
    intro g z _ hg
    by_cases hz : g z ∈ U
    · exact hφ.2.2 g z hz hg
    have h0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@hφ.2.1 _) hz)
    have h0' : ∀ᶠ y in 𝓝 z, φ (g y) = 0 := hg.continuousAt.eventually h0
    refine ⟨1,_,h0',?_⟩
    intro x hx y hy
    simp only [Function.comp_apply,show φ (g x) = 0 from hx,show φ (g y) = 0 from hy,
      edist_self]
    exact bot_le
  obtain ⟨hF,hG,he⟩ := hw φ ht
  refine ⟨hF.mono_measure (Measure.restrict_mono hU le_rfl),
    hG.mono_measure (Measure.restrict_mono hU le_rfl),?_⟩
  let F (x : M) := ‖mgradient I u x‖ ^ (p-2) * ⟪mgradient I u x, mgradient I φ x⟫_ℝ
  let G (x : M) := f (u x) * φ x
  have hf (x : M) (hx : x ∉ U) : F x = 0 := by
    have h0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@hφ.2.1 _) hx)
    have hz : mgradient I φ x = 0 := mgradient_eq_zero_iff.mpr
      (h0.mvfderiv_eq.trans mvfderiv_zero)
    unfold F
    rw [hz,inner_zero_right,mul_zero]
  have hg (x : M) (hx : x ∉ U) : G x = 0 := by
    have h0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@hφ.2.1 _) hx)
    simp [G,show φ x = 0 from h0.eq_of_nhds]
  change (∫ x in Ω, F x ∂ν) = ∫ x in Ω, G x ∂ν at he
  change (∫ x in U, F x ∂ν) = ∫ x in U, G x ∂ν
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    setIntegral_eq_integral_of_forall_compl_eq_zero hg]
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hf x (mt (@hU x) hx)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hg x (mt (@hU x) hx))] at he

omit [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem gradient_excessTest (o : M) {x : M} (hx : x ∈ ball o R)
    (du : MDifferentiableAt I 𝓘(ℝ) u x)
    (dr : MDifferentiableAt I 𝓘(ℝ) (dist · o) x)
    (hv : ContinuousOn v (Icc 0 R))
    (hJ : ∀ t ∈ Icc 0 R, J t = ∫ y in (0:ℝ)..t, v y) (b δ : ℝ) :
    mgradient I (excessTest o R b δ J u) x =
      (2 * excess o b δ J u x) •
        ((-(δ * v (dist x o))) • mgradient I (dist · o) x - mgradient I u x) := by
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.mp hx)
  obtain ⟨A,_,he,hd⟩ := extend_primitive hR hv hJ
  let B := fun t => b - δ * A t
  let d := fun y => dist y o
  let G := B ∘ d + -u
  let P := fun t : ℝ => (max t 0)^2
  have hdx : dist x o ∈ Icc 0 R := ⟨dist_nonneg,(mem_ball.mp hx).le⟩
  have db : HasDerivAt B (-(δ * v (dist x o))) (d x) :=
    ((hd _ hdx).const_mul δ).const_sub b
  have dg := db.differentiableAt.comp_mdifferentiableAt dr
  have hG : MDifferentiableAt I 𝓘(ℝ) G x := dg.add du.neg
  have hgrad : mgradient I G x = mgradient I (B ∘ d) x + mgradient I (-u) x := by
    unfold G
    simp only [mgradient_def,mvfderiv_add dg du.neg,map_add]
  have hEq : excessTest o R b δ J u =ᶠ[𝓝 x] P ∘ G := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [excessTest,indicator_of_mem hy,excess,
      he (show dist y o ∈ Icc 0 R from ⟨dist_nonneg,(mem_ball.mp hy).le⟩)]
    simp only [P,G,Pi.add_apply,Pi.neg_apply,Function.comp_apply,B,d,sub_eq_add_neg]
  have hEq' : mgradient I (excessTest o R b δ J u) x = mgradient I (P ∘ G) x := by
    rw [mgradient_def,mgradient_def,hEq.mvfderiv_eq]
  have hw : excess o b δ J u x = max (G x) 0 := by
    rw [excess,he hdx]
    simp only [G,Pi.add_apply,Pi.neg_apply,Function.comp_apply,B,d,sub_eq_add_neg]
  rw [hEq',mgradient_comp_hasDerivAt (WeakRay.positive_square_deriv _) hG,
    hw,hgrad,mgradient_neg,mgradient_comp_hasDerivAt db dr,sub_eq_add_neg]

/-- The scalar monotonicity term has the favorable sign whether the
solution's slope exceeds the model slope or falls below it. -/
theorem flux_scalar_bound {X V : ℝ} (hp : 1 < p) (hX : 0 ≤ X) (hV : 0 ≤ V) :
    X ^ (p-1) * (V - X) ≤ V ^ (p-1) * (V - X) := by
  rcases le_total X V with h | h
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hX h (sub_pos.mpr hp).le)
      (sub_nonneg.mpr h)
  exact mul_le_mul_of_nonpos_right (Real.rpow_le_rpow hV h (sub_pos.mpr hp).le)
    (sub_nonpos.mpr h)

/-- A pointwise comparison of weak flux integrands. This includes zero
gradient when p < 2, with no division by the norm of the gradient. -/
theorem excess_inner_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {s w : ℝ} (hp : 1 < p) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (X N : F) (hN : ‖N‖ ≤ 1) :
    ‖X‖ ^ (p-2) * ⟪X,(2*w) • ((-(δ*s)) • N - X)⟫_ℝ ≤
      δ ^ (p-1) * (2*w * s ^ (p-1) * (δ*s - ‖X‖)) := by
  have hv := mul_nonneg hδ hs
  have h2 := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hw
  have hi : -⟪X,N⟫_ℝ ≤ ‖X‖ := by
    have h := (neg_le_abs ⟪X,N⟫_ℝ).trans (abs_real_inner_le_norm X N)
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hN)
  have he : ‖X‖ ^ (p-2) * ‖X‖ = ‖X‖ ^ (p-1) := by
    rcases (norm_nonneg X).eq_or_lt with h | h
    · rw [← h,mul_zero,Real.zero_rpow (sub_pos.mpr hp).ne']
    rw [← Real.rpow_add_one h.ne',show p-2+1 = p-1 by ring]
  rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  calc
    _ ≤ ‖X‖ ^ (p-2) * (2*w * (δ*s * ‖X‖ - ‖X‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
      apply mul_le_mul_of_nonneg_left _ h2
      rw [neg_mul,← mul_neg]
      exact sub_le_sub (mul_le_mul_of_nonneg_left hi hv) le_rfl
    _ = 2*w * ((‖X‖ ^ (p-2) * ‖X‖) * (δ*s - ‖X‖)) := by ring
    _ ≤ 2*w * ((δ*s) ^ (p-1) * (δ*s - ‖X‖)) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (flux_scalar_bound hp (norm_nonneg _) hv) h2
    _ = _ := by rw [Real.mul_rpow hδ hs]; ring

variable [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem norm_gradient_excessTest (o : M) {x : M} (hx : x ∈ ball o R)
    (du : MDifferentiableAt I 𝓘(ℝ) u x)
    (dr : MDifferentiableAt I 𝓘(ℝ) (dist · o) x)
    (hv : ContinuousOn v (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ v t)
    (hJ : ∀ t ∈ Icc 0 R, J t = ∫ y in (0:ℝ)..t, v y) (b : ℝ) (hδ : 0 ≤ δ) :
    ‖mgradient I (excessTest o R b δ J u) x‖ ≤
      2 * excess o b δ J u x * (δ * v (dist x o) + ‖mgradient I u x‖) := by
  have hN : ‖mgradient I (dist · o) x‖ ≤ 1 := by
    simpa using norm_mgradient_le_of_lipschitzOn univ_mem
      (LipschitzWith.dist_left o).lipschitzOnWith dr
  have hw : 0 ≤ 2 * excess o b δ J u x :=
    mul_nonneg (by norm_num) (le_max_right _ _)
  have hs := mul_nonneg hδ (hn _ ⟨dist_nonneg,(mem_ball.mp hx).le⟩)
  rw [gradient_excessTest o hx du dr hv hJ b δ,norm_smul,Real.norm_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul,norm_neg,Real.norm_of_nonneg hs]
  exact mul_le_of_le_one_right hs hN

variable [CompleteSpace M] [IsLocallyFiniteMeasure ν]

/-- Weak comparison with the model on the right-hand side. Its radial
velocity is v and the comparison function is b - δ J. -/
theorem excess_estimate (o : M) (hac : ν ≪ TauCeti.riemannianVolume I M)
    (hR : 0 < R) (hp : 1 < p) (hδ : 0 ≤ δ) (hΩ : IsOpen Ω)
    (hs : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : WeakOn I ν Ω p u f) (hv : ContinuousOn v (Icc 0 R))
    (hn : ∀ t ∈ Icc 0 R, 0 ≤ v t)
    (hJ : ∀ t ∈ Icc 0 R, J t = ∫ x in (0:ℝ)..t, v x)
    (hb : ∀ x ∈ sphere o R, b < δ * J R + u x) :
    IntegrableOn (fun x => f (u x) * excess o b δ J u x ^ 2) (ball o R) ν ∧
      (∫ x in ball o R, f (u x) * excess o b δ J u x ^ 2 ∂ν) ≤
        δ ^ (p-1) * ∫ x in ball o R, excessFlux I o p b δ J v u x ∂ν := by
  let : ProperSpace M := properSpace_of_completeSpace I
  have hc := isCompact_closedBall o R
  have ht := excess_test_mem o hR hΩ hs hu hc hv hJ hb
  obtain ⟨hF,hG,he⟩ := (hw.mono (ball_subset_closedBall.trans hs)) _ ht
  have hg : (fun x => f (u x) * excessTest o R b δ J u x) =ᵐ[ν.restrict (ball o R)]
      fun x => f (u x) * excess o b δ J u x ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [excessTest,indicator_of_mem hx]
  obtain ⟨A,hA,heA,_⟩ := extend_primitive hR hv hJ
  have hJc : ContinuousOn J (Icc 0 R) := hA.continuous.continuousOn.congr heA
  have hcF := continuousOn_excessFlux o b δ hp hJc hv (hu.continuousOn.mono hs)
    ((continuousOn_norm_mgradient hΩ hu).mono hs)
  have hi : IntegrableOn (excessFlux I o p b δ J v u) (ball o R) ν :=
    (hcF.integrableOn_compact hc).mono_set ball_subset_closedBall
  refine ⟨hG.congr hg,?_⟩
  rw [← integral_congr_ae hg,← he,← integral_const_mul]
  apply integral_mono_ae hF (hi.const_mul _)
  have hr := hac.ae_le ((LipschitzWith.dist_left o).ae_mdifferentiableAt (I := I))
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hr] with x hx dr
  have du := (hu.contMDiffAt (hΩ.mem_nhds (hs
    (ball_subset_closedBall hx)))).mdifferentiableAt (by norm_num)
  have hN : ‖mgradient I (dist · o) x‖ ≤ 1 := by
    simpa using norm_mgradient_le_of_lipschitzOn univ_mem
      (LipschitzWith.dist_left o).lipschitzOnWith dr
  rw [gradient_excessTest o hx du dr hv hJ b δ]
  exact excess_inner_bound hp hδ (hn _ ⟨dist_nonneg,(mem_ball.mp hx).le⟩)
    (show 0 ≤ excess o b δ J u x from le_max_right _ _) _ _ hN

end PLaplace.VolumeTransfer
