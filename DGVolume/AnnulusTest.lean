module

public import AnnulusRay
public import ExcessTest

@[expose] public section

/-!
# The weak equation tested by annular excess

The model speed is extended by a constant inside the smaller sphere.
Only its primitive is used there. The test vanishes on neighborhoods of
both boundary spheres and agrees locally with the ordinary squared excess
throughout the annulus.
-/

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Set Filter MeasureTheory Topology Metric TauCeti.Manifold
open PLaplace.Intrinsic PLaplace.WeakRay
open scoped Manifold ContDiff NNReal ENNReal InnerProductSpace Interval

variable {m : ℕ} {K a R p b δ : ℝ} {v J : ℝ → ℝ}

theorem annulus_extension (m : ℕ) (p : ℝ) (hk : 0 ≤ K) (ha : 0 < a) (hR : a < R) :
    ∃ v J : ℝ → ℝ, ContinuousOn v (Icc 0 R) ∧ ContinuousOn J (Icc 0 R) ∧
      (∀ t ∈ Icc 0 R, 0 ≤ v t) ∧ (∀ t ∈ Icc 0 R, J t = ∫ x in (0:ℝ)..t, v x) ∧
      EqOn v (annulusSpeed m p K) (Icc a R) ∧
      ∀ t ∈ Icc a R, J R - J t = annulusProfile m p K R t := by
  let v (t : ℝ) := annulusSpeed m p K (max t a)
  let J (t : ℝ) := ∫ x in (0:ℝ)..t, v x
  have hc : ContinuousOn v (Icc 0 R) :=
    (annulus_speed_continuous m p hk ha R).comp
      (continuous_id.max continuous_const).continuousOn
      (fun t ht => ⟨le_max_right _ _,max_le ht.2 hR.le⟩)
  have hc' : ContinuousOn v (uIcc 0 R) := by rwa [uIcc_of_le (ha.trans hR).le]
  have hJ := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
    hc'.intervalIntegrable left_mem_uIcc
  rw [uIcc_of_le (ha.trans hR).le] at hJ
  have he : EqOn v (annulusSpeed m p K) (Icc a R) :=
    fun t ht => by simp only [v,max_eq_left ht.1]
  refine ⟨v,J,hc,hJ,fun t _ => (annulus_speed_pos m p hk (ha.trans_le
    (le_max_right t a))).le,fun _ _ => rfl,he,?_⟩
  intro t ht
  have hi : IntervalIntegrable v volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (ha.le.trans ht.1)]
    exact hc.mono (Icc_subset_Icc_right ht.2)
  have hj : IntervalIntegrable v volume t R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.2]
    exact hc.mono (Icc_subset_Icc_left (ha.le.trans ht.1))
  unfold J
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,add_sub_cancel_left]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.2]
  exact he.mono (Icc_subset_Icc_left ht.1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {u : M → ℝ} {f : ℝ → ℝ} {Ω : Set M}

section Truncation

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
theorem annulus_indicator_test (o : M) {φ : M → ℝ}
    (ht : Test I (ball o R) φ) (hz : ∀ x ∈ sphere o a, φ =ᶠ[𝓝 x] 0) :
    Test I (ball o R \ closedBall o a) ((ball o R \ closedBall o a).indicator φ) := by
  let U := ball o R \ closedBall o a
  have ho : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
  have hs : Function.support (U.indicator φ) ⊆ Function.support φ := by
    intro x hx
    by_cases h : x ∈ U
    · exact fun h0 => hx ((indicator_of_mem h φ).trans h0)
    exact (hx (indicator_of_notMem h _)).elim
  refine ⟨ht.1.mono hs,?_,?_⟩
  · intro x hx
    refine ⟨ht.2.1 (closure_mono hs hx),?_⟩
    intro hcl
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    rcases (mem_closedBall.mp hcl).eq_or_lt with h | h
    · filter_upwards [hz x (mem_sphere.mpr h)] with y hy
      by_cases h' : y ∈ U
      · exact (indicator_of_mem h' φ).trans hy
      exact indicator_of_notMem h' _
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr h)] with y hy
    exact indicator_of_notMem (show y ∉ U from fun h' =>
      h'.2 (ball_subset_closedBall hy)) _
  intro g z hz' hg
  obtain ⟨L,t,hzt,hl⟩ := ht.2.2 g z hz'.1 hg
  refine ⟨L,_,inter_mem hzt (hg.continuousAt.preimage_mem_nhds (ho.mem_nhds hz')),?_⟩
  intro x hx y hy
  rw [Function.comp_apply,Function.comp_apply,
    indicator_of_mem (show g x ∈ U from hx.2),indicator_of_mem (show g y ∈ U from hy.2)]
  exact hl hx.1 hy.1

end Truncation

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {ν : Measure M} [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompleteSpace M] [IsLocallyFiniteMeasure ν]

/-- Compare against a radial function on the open annulus. Strict
boundary gaps are used only to give the test compact support there. -/
theorem annulus_pairing (o : M) (hac : ν ≪ TauCeti.riemannianVolume I M)
    (ha : 0 < a) (hR : a < R) (hp : 1 < p) (hδ : 0 ≤ δ)
    (hΩ : IsOpen Ω) (hs : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : WeakOn I ν Ω p u f) (hv : ContinuousOn v (Icc 0 R))
    (hn : ∀ t ∈ Icc 0 R, 0 ≤ v t)
    (hJ : ∀ t ∈ Icc 0 R, J t = ∫ x in (0:ℝ)..t, v x)
    (hb : ∀ x ∈ sphere o a, b < δ * J a + u x)
    (ho : ∀ x ∈ sphere o R, b < δ * J R + u x) :
    let U := ball o R \ closedBall o a
    IntegrableOn (fun x => f (u x) * excess o b δ J u x ^ 2) U ν ∧
    IntegrableOn (excessFlux I o p b δ J v u) U ν ∧
      (∫ x in U, f (u x) * excess o b δ J u x ^ 2 ∂ν) ≤
        δ ^ (p-1) * ∫ x in U, excessFlux I o p b δ J v u x ∂ν := by
  let : ProperSpace M := properSpace_of_completeSpace I
  let U := ball o R \ closedBall o a
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
  have hsub : U ⊆ closedBall o R := fun _ hx => ball_subset_closedBall hx.1
  have hc := isCompact_closedBall o R
  have ht := excess_test_mem o (ha.trans hR) hΩ hs hu hc hv hJ ho
  obtain ⟨A,hA,heA,_⟩ := extend_primitive (ha.trans hR) hv hJ
  have hJc : ContinuousOn J (Icc 0 R) := hA.continuous.continuousOn.congr heA
  have hzero (x : M) (hx : x ∈ sphere o a) : excessTest o R b δ J u =ᶠ[𝓝 x] 0 := by
    have he := mem_sphere.mp hx
    have hxr : x ∈ ball o R := mem_ball.mpr (he.trans_lt hR)
    have hlt : b < δ * J (dist x o) + u x := by rw [he]; exact hb x hx
    have hcontJ : ContinuousOn (fun y => J (dist y o)) (ball o R) :=
      hJc.comp (LipschitzWith.dist_left o).continuous.continuousOn
        (fun _ hy => ⟨dist_nonneg,(mem_ball.mp hy).le⟩)
    have hcont : ContinuousAt (fun y => δ * J (dist y o) + u y) x :=
      (continuousAt_const.mul (hcontJ.continuousAt (isOpen_ball.mem_nhds hxr))).add
        (hu.continuousOn.continuousAt (hΩ.mem_nhds (hs (ball_subset_closedBall hxr))))
    filter_upwards [hcont.eventually (lt_mem_nhds hlt),isOpen_ball.mem_nhds hxr] with y hy hyr
    have h : b - δ * J (dist y o) - u y ≤ 0 :=
      sub_nonpos.mpr (sub_le_iff_le_add'.mpr (le_of_lt hy))
    simp [excessTest,indicator_of_mem hyr,excess,max_eq_right h]
  have ht' := annulus_indicator_test o ht hzero
  obtain ⟨hF,hG,he⟩ := (hw.mono (hsub.trans hs)) _ ht'
  let φ := U.indicator (excessTest o R b δ J u)
  have hg : (fun x => f (u x) * φ x) =ᵐ[ν.restrict U]
      fun x => f (u x) * excess o b δ J u x ^ 2 := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    unfold φ
    rw [indicator_of_mem hx,excessTest,indicator_of_mem hx.1]
  have hcF := continuousOn_excessFlux o b δ hp hJc hv (hu.continuousOn.mono hs)
    ((continuousOn_norm_mgradient hΩ hu).mono hs)
  have hi : IntegrableOn (excessFlux I o p b δ J v u) U ν :=
    (hcF.integrableOn_compact hc).mono_set hsub
  refine ⟨hG.congr hg,hi,?_⟩
  rw [← integral_congr_ae hg]
  refine he.symm.trans_le ?_
  rw [← integral_const_mul]
  apply integral_mono_ae hF (hi.const_mul _)
  have hr := hac.ae_le ((LipschitzWith.dist_left o).ae_mdifferentiableAt (I := I))
  filter_upwards [ae_restrict_mem hU.measurableSet,ae_restrict_of_ae hr] with x hx dr
  have du := (hu.contMDiffAt (hΩ.mem_nhds (hs (hsub hx)))).mdifferentiableAt (by norm_num)
  have hN : ‖mgradient I (dist · o) x‖ ≤ 1 := by
    simpa using norm_mgradient_le_of_lipschitzOn univ_mem
      (LipschitzWith.dist_left o).lipschitzOnWith dr
  have hloc : φ =ᶠ[𝓝 x] excessTest o R b δ J u := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact indicator_of_mem hy (excessTest o R b δ J u)
  have hg' : mgradient I φ x = mgradient I (excessTest o R b δ J u) x := by
    rw [mgradient_def,mgradient_def,hloc.mvfderiv_eq]
  change ‖mgradient I u x‖ ^ (p-2) * ⟪mgradient I u x, mgradient I φ x⟫_ℝ ≤ _
  rw [hg',gradient_excessTest o hx.1 du dr hv hJ b δ]
  exact excess_inner_bound hp hδ (hn _ ⟨dist_nonneg,(mem_ball.mp hx.1).le⟩)
    (show 0 ≤ excess o b δ J u x from le_max_right _ _) _ _ hN

/-- The sign convention for G matches the ray inequality. The integral
of G on the full ball is unchanged by extending the integrand by zero. -/
theorem annulus_excess_estimate (o : M) (hac : ν ≪ TauCeti.riemannianVolume I M)
    (ha : 0 < a) (hR : a < R) (hp : 1 < p) (hk : 0 ≤ K) (hδ : 0 ≤ δ)
    (hΩ : IsOpen Ω) (hs : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : WeakOn I ν Ω p u f)
    (hb : ∀ x ∈ sphere o a, δ * annulusProfile m p K R a < u x)
    (ho : ∀ x ∈ sphere o R, 0 < u x) :
    let U := ball o R \ closedBall o a
    let w := fun x => max (δ * annulusProfile m p K R (dist x o) - u x) 0
    let G := U.indicator (fun x =>
      let v := annulusSpeed m p K (dist x o);
      -(2*w x*v^(p-1)*(δ*v - ‖mgradient I u x‖)))
    IntegrableOn (fun x => f (u x) * w x ^ 2) U ν ∧ IntegrableOn G (ball o R) ν ∧
    (∫ x in U, f (u x) * w x ^ 2 ∂ν) ≤
      -(δ ^ (p-1)) * ∫ x in ball o R, G x ∂ν := by
  let U := ball o R \ closedBall o a
  let w := fun x => max (δ * annulusProfile m p K R (dist x o) - u x) 0
  let G := U.indicator (fun x =>
    let v := annulusSpeed m p K (dist x o);
    -(2*w x*v^(p-1)*(δ*v - ‖mgradient I u x‖)))
  have hU : MeasurableSet U := (isOpen_ball.sdiff isClosed_closedBall).measurableSet
  obtain ⟨v,J,hv,_,hn,hJ,hev,heJ⟩ := annulus_extension m p hk ha hR
  let b := δ * J R
  have he (t : ℝ) (ht : t ∈ Icc a R) : b - δ * J t = δ * annulusProfile m p K R t := by
    unfold b
    rw [← mul_sub,heJ t ht]
  have hb' (x : M) (hx : x ∈ sphere o a) : b < δ * J a + u x := by
    rw [← sub_lt_iff_lt_add',he a (left_mem_Icc.mpr hR.le)]
    exact hb x hx
  have ho' (x : M) (hx : x ∈ sphere o R) : b < δ * J R + u x :=
    lt_add_of_pos_right _ (ho x hx)
  obtain ⟨hi,hF,hineq⟩ := annulus_pairing o hac ha hR hp hδ hΩ hs hu hw hv hn hJ hb' ho'
  have hr (x : M) (hx : x ∈ U) : dist x o ∈ Icc a R :=
    ⟨(lt_of_not_ge (mt mem_closedBall.mpr hx.2)).le,(mem_ball.mp hx.1).le⟩
  have hew : EqOn (excess o b δ J u) w U := by
    intro x hx
    unfold w
    rw [excess,he _ (hr _ hx)]
  have heq : EqOn (fun x => f (u x) * excess o b δ J u x ^ 2)
      (fun x => f (u x) * w x ^ 2) U := by
    intro x hx
    dsimp only
    rw [hew hx]
  have heG : G = U.indicator (-(excessFlux I o p b δ J v u)) := by
    funext x
    unfold G
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,indicator_of_mem hx,Pi.neg_apply,excessFlux,hew hx,hev (hr _ hx)]
    rw [indicator_of_notMem hx,indicator_of_notMem hx]
  refine ⟨hi.congr_fun heq hU,?_,?_⟩
  · change IntegrableOn G (ball o R) ν
    rw [heG]
    exact (hF.neg.integrable_indicator hU).integrableOn
  change (∫ x in U, f (u x) * w x ^ 2 ∂ν) ≤ -(δ ^ (p-1)) * ∫ x in ball o R, G x ∂ν
  have hsub : U ⊆ ball o R := fun _ hx => hx.1
  rw [← setIntegral_congr_fun hU heq,heG,setIntegral_indicator hU,
    inter_eq_right.mpr hsub]
  simp only [Pi.neg_apply,integral_neg,neg_mul_neg]
  exact hineq

end PLaplace.VolumeTransfer
