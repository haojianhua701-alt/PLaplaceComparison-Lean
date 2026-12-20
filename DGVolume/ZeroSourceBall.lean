module

public import SmoothResults
public import FirstSource
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! # A ball comparison allowing the actual source to vanish

The weak minimum principle follows by testing with the squared positive
part of a constant minus u. After a strict rescaling of the radial
barrier, the excess vanishes wherever the prescribed lower bound is
positive. The minimum principle on the corresponding concentric balls
then controls the center even if the source vanishes nearby.
-/

@[expose] public section

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.Existence PLaplace.WeakRay PLaplace.PolarIntegral
open scoped Manifold ContDiff ENNReal NNReal Interval InnerProductSpace

private theorem vanish_ball_of_nonpos {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {ν : Measure X} [ν.IsOpenPosMeasure] {o : X} {R : ℝ} {F : X → ℝ}
    (hc : ContinuousOn F (ball o R)) (hn : ∀ x ∈ ball o R, 0 ≤ F x)
    (hi : IntegrableOn F (ball o R) ν) (hs : ∫ x in ball o R, F x ∂ν ≤ 0)
    (x : X) (hx : x ∈ ball o R) : F x = 0 := by
  by_contra he
  have hnn : 0 ≤ᵐ[ν.restrict (ball o R)] F := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hn y hy
  apply hs.not_gt
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnn hi).mpr
  apply ν.measure_pos_of_mem_nhds (x := x)
  have ht := isOpen_ball.mem_nhds hx
  filter_upwards [(hc.continuousAt ht).eventually_ne he,ht] with y hy hy'
  exact ⟨hy,hy'⟩

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u G : M → ℝ} {Ω : Set M} {K p R : ℝ} {f h : ℝ → ℝ}

local instance zeroBallBorel : MeasurableSpace M := borel M
local instance zeroBallIsBorel : BorelSpace M := ⟨rfl⟩


theorem minimum_on_ball (o : M) (hp : 1 < p) (hR : 0 < R)
    (hΩ : IsOpen Ω) (hsub : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : WeakOn I (dV I M) Ω p u f) (hn : ∀ x ∈ ball o R, 0 ≤ f (u x))
    (hout : ∃ q, q ∉ ball o R) {a : ℝ} (ha : ∀ x ∈ sphere o R, a ≤ u x) : a ≤ u o := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : (dV I M).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (bundleMetric I M)
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  let φ := excessTest o R b 0 (fun _ => 0) u
  let w := fun x => max (b - u x) 0
  let P := fun t : ℝ => (max (b - t) 0)^2
  have ht : PLaplace.Intrinsic.Test I (ball o R) φ := by
    apply excess_test_mem o hR hΩ hsub hu (isCompact_closedBall o R)
      (show ContinuousOn (fun _ => (0:ℝ)) (Icc 0 R) from continuousOn_const)
    · intro t _
      simp
    intro x hx
    simpa using hb.trans_le (ha x hx)
  obtain ⟨hF,_,he⟩ := (hw.mono (ball_subset_closedBall.trans hsub)) φ ht
  have hP (t : ℝ) : HasDerivAt P (-(2*max (b-t) 0)) t := by
    have hd : HasDerivAt (fun s : ℝ => b-s) (-1) t := (hasDerivAt_id' t).const_sub b
    simpa only [P,Function.comp_def,mul_neg,mul_one] using
      (WeakRay.positive_square_deriv (b-t)).comp t hd
  have hφ (x : M) (hx : x ∈ ball o R) : φ =ᶠ[𝓝 x] P ∘ u := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp [φ,excessTest,indicator_of_mem hy,excess,P]
  have h0 (x : M) (hx : x ∉ ball o R) : φ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (mt (@ht.2.1 _) hx)
  have du (x : M) (hx : x ∈ ball o R) : MDifferentiableAt I 𝓘(ℝ) u x :=
    (hu.contMDiffAt (hΩ.mem_nhds (hsub (ball_subset_closedBall hx)))).mdifferentiableAt
      (by norm_num)
  have hgrad (x : M) (hx : x ∈ ball o R) :
      mgradient I φ x = (-(2 * w x)) • mgradient I u x := by
    have heq : mgradient I φ x = mgradient I (P ∘ u) x := by
      rw [mgradient_def,mgradient_def,(hφ x hx).mvfderiv_eq]
    rw [heq,mgradient_comp_hasDerivAt (hP _) (du x hx)]
  let F := fun x => 2 * w x * ‖mgradient I u x‖ ^ p
  have hneg : (fun x => ‖mgradient I u x‖ ^ (p-2) *
      ⟪mgradient I u x,mgradient I φ x⟫_ℝ) =ᵐ[(dV I M).restrict (ball o R)] -F := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [hgrad x hx,real_inner_smul_right,real_inner_self_eq_norm_sq,Pi.neg_apply]
    unfold F
    have hex : ‖mgradient I u x‖ ^ (p-2) * ‖mgradient I u x‖^2 =
        ‖mgradient I u x‖ ^ p := by
      rcases (norm_nonneg (mgradient I u x)).eq_or_lt with h|h
      · rw [← h,zero_pow (by decide : 2 ≠ 0),mul_zero,Real.zero_rpow (zero_lt_one.trans hp).ne']
      rw [← Real.rpow_natCast,← Real.rpow_add h,Nat.cast_ofNat,sub_add_cancel]
    rw [← hex]
    ring
  have hi : IntegrableOn F (ball o R) (dV I M) := by
    change Integrable F ((dV I M).restrict (ball o R))
    simpa only [neg_neg] using (hF.congr hneg).neg
  have hl : (∫ x in ball o R, F x ∂dV I M) ≤ 0 := by
    rw [integral_congr_ae hneg,integral_neg'] at he
    apply neg_nonneg.mp
    rw [he]
    apply setIntegral_nonneg measurableSet_ball
    intro x hx
    rw [(hφ x hx).eq_of_nhds]
    exact mul_nonneg (hn x hx) (sq_nonneg _)
  have hc : ContinuousOn F (ball o R) := by
    have hs := ball_subset_closedBall.trans hsub
    have hW : ContinuousOn w (ball o R) :=
      (continuousOn_const.sub (hu.continuousOn.mono hs)).sup continuousOn_const
    exact (continuousOn_const.mul hW).mul
      (((continuousOn_norm_mgradient hΩ hu).mono hs).rpow_const
        (fun _ _ => Or.inr (zero_lt_one.trans hp).le))
  have hz := vanish_ball_of_nonpos hc (fun x _ => mul_nonneg
    (mul_nonneg (by norm_num) (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _)) hi hl
  have hd : MDifferentiable I 𝓘(ℝ) φ := by
    intro x
    by_cases hx : x ∈ ball o R
    · exact ((hP _).differentiableAt.comp_mdifferentiableAt (du x hx)).congr_of_eventuallyEq
        (hφ x hx)
    exact (mdifferentiableAt_const (c := (0:ℝ))).congr_of_eventuallyEq (h0 x hx)
  have hzero (x : M) : mfderiv I 𝓘(ℝ) φ x = 0 := by
    apply TauCeti.mvfderiv_eq_zero_iff.mp
    by_cases hx : x ∈ ball o R
    · apply mgradient_eq_zero_iff.mp
      rw [hgrad x hx]
      by_cases hu0 : mgradient I u x = 0
      · rw [hu0,smul_zero]
      have hg := Real.rpow_pos_of_pos (norm_pos_iff.mpr hu0) p
      have hw0 : 2 * w x = 0 := (mul_eq_zero.mp (hz x hx)).resolve_right hg.ne'
      rw [hw0,neg_zero,zero_smul]
    exact (h0 x hx).mvfderiv_eq.trans mvfderiv_zero
  obtain ⟨q,hq⟩ := hout
  have heq := hd.apply_eq_of_mfderiv_eq_zero hzero o q
  rw [(hφ o (mem_ball_self hR)).eq_of_nhds,(h0 q hq).eq_of_nhds] at heq
  change (max (b-u o) 0)^2 = 0 at heq
  have hmax : max (b-u o) 0 = 0 := sq_eq_zero_iff.mp heq
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hmax)

/-- Lemma 2.6 with the actual, unnormalized iterated integral.
The zero-curvature case is included. -/
theorem lemma_2_6_nonneg (o : M) (hn : 2 ≤ Module.finrank ℝ E)
    (hp : 1 < p) (hk : 0 ≤ K) (hR : 0 < R)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hh : ContinuousOn h (Icc 0 R)) (hnn : ∀ t ∈ Icc 0 R, 0 ≤ h t)
    (hΩ : IsOpen Ω) (hsub : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : WeakOn I (dV I M) Ω p u f)
    (hle : ∀ x ∈ ball o R, h (dist x o) ≤ f (u x))
    (hs : (sphere o R).Nonempty) :
    (∫ t in (0:ℝ)..R, (∫ s in (0:ℝ)..t,
        (weight K s / weight K t) ^ (Module.finrank ℝ E - 1) * h s) ^ (1 / (p - 1))) ≤
      u o - sInf (u '' sphere o R) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsLocallyFiniteMeasure (dV I M) := volume_locallyFinite (bundleMetric I M)
  have : (dV I M).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (bundleMetric I M)
  let m := Module.finrank ℝ E - 1
  let v := speed m p (weight K) h
  let J := barrier m p K h
  obtain ⟨hv,_,hnv,hJ,hzero,_,_⟩ := barrier_spec m hp hk hR hh hnn
  have huc := hu.continuousOn.mono hsub
  rw [← barrier_eq_double_integral]
  refine StrictBall.drop hs (huc.mono sphere_subset_closedBall) hzero ?_
  intro δ hδ b hb
  let w := excess o b δ J u
  let G := excessFlux I o p b δ J v u
  let H := fun x => h (dist x o)
  have hw' : ContinuousOn w (closedBall o R) := continuousOn_excess o b δ hJ huc
  have hG : ContinuousOn G (closedBall o R) :=
    continuousOn_excessFlux o b δ hp hJ hv huc ((continuousOn_norm_mgradient hΩ hu).mono hsub)
  have hH : ContinuousOn H (closedBall o R) :=
    hh.comp ((LipschitzWith.dist_left o).continuous.continuousOn)
      (fun _ hx => ⟨dist_nonneg,mem_closedBall.mp hx⟩)
  have hH' : ContinuousOn (fun x => H x * w x ^ 2) (closedBall o R) :=
    hH.mul (hw'.pow 2)
  have hi : IntegrableOn (fun x => H x * w x ^ 2) (ball o R) (dV I M) :=
    (hH'.integrableOn_compact (isCompact_closedBall o R)).mono_set ball_subset_closedBall
  have hj : IntegrableOn G (ball o R) (dV I M) :=
    (hG.integrableOn_compact (isCompact_closedBall o R)).mono_set ball_subset_closedBall
  obtain ⟨ht,ht'⟩ := excess_estimate (ν := dV I M) o (volume_absolutelyContinuous (bundleMetric I M))
    hR hp hδ.1.le hΩ hsub hu hw hv (fun t ht => (hnv t ht).1)
      (J := J) (fun _ _ => rfl) hb
  have hein : 0 ≤ ∫ x in ball o R, (H x * w x ^ 2 - G x) ∂dV I M :=
    polar_excess o hn hp hk hR hRic hh hnn hΩ hsub hu b δ (hH'.sub hG) (fun _ => rfl)
  rw [integral_sub hi hj] at hein
  have hF : ∀ x ∈ ball o R, 0 ≤ f (u x) := by
    intro x hx
    exact (hnn (dist x o) ⟨dist_nonneg,(mem_ball.mp hx).le⟩).trans (hle x hx)
  have hle' := setIntegral_mono_on hi ht measurableSet_ball
    (fun x hx => mul_le_mul_of_nonneg_right (hle x hx) (sq_nonneg (w x)))
  have hd := Real.rpow_lt_one hδ.1.le hδ.2 (sub_pos.mpr hp)
  have hzeroInt : ∫ x in ball o R, H x * w x ^ 2 ∂dV I M ≤ 0 := by
    have hc := hle'.trans (ht'.trans (mul_le_mul_of_nonneg_left
      (sub_nonneg.mp hein) (Real.rpow_nonneg hδ.1.le _)))
    by_contra! hh'
    exact (mul_lt_of_lt_one_left hh' hd).not_ge hc
  have hz := vanish_ball_of_nonpos (hH'.mono ball_subset_closedBall)
    (fun x hx => mul_nonneg (hnn (dist x o) ⟨dist_nonneg,(mem_ball.mp hx).le⟩) (sq_nonneg (w x))) hi hzeroInt
  obtain ⟨q,hq⟩ := hs
  have hout (t : ℝ) (ht : t ≤ R) : ∃ q, q ∉ ball o t :=
    ⟨q,fun h => (mem_ball.mp h).not_ge (ht.trans_eq (mem_sphere.mp hq).symm)⟩
  have hfull : 0 ≤ u o - b + δ * J R := by
    have hmin : b - δ * J R ≤ u o :=
      minimum_on_ball o hp hR hΩ hsub hu hw hF (hout _ le_rfl)
        (fun x hx => sub_le_iff_le_add'.mpr (hb x hx).le)
    linarith
  have hpos (t : ℝ) (ht : t ∈ Ioo 0 R) (hht : 0 < h t) : 0 ≤ u o - b + δ * J t := by
    have hmin : b - δ * J t ≤ u o := by
      apply minimum_on_ball o hp ht.1 hΩ ((closedBall_subset_closedBall ht.2.le).trans hsub)
        hu hw (fun y hy => hF y (ball_subset_ball ht.2.le hy)) (hout _ ht.2.le)
      intro x hx
      have hdist := mem_sphere.mp hx
      have h0 := hz x (mem_ball.mpr (hdist.trans_lt ht.2))
      have hx0 : H x ≠ 0 := by unfold H; rw [hdist]; exact hht.ne'
      have he : w x = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hx0)
      unfold w excess at he
      rw [hdist] at he
      exact sub_nonpos.mp ((le_max_left _ _).trans_eq he)
    linarith
  have h0 := barrier_first (m := m) hp hk hR hh hnn hδ.1 hpos hfull
  change max (b - δ * J (dist o o) - u o) 0 = 0
  rw [dist_self,show J 0 = 0 from hzero,mul_zero,sub_zero]
  exact max_eq_right (sub_nonpos.mpr (sub_nonneg.mp h0))

theorem lemma_2_6_nonneg_smooth (o : M) (hn : 2 ≤ Module.finrank ℝ E)
    (hp : 1 < p) (hk : 0 ≤ K) (hR : 0 < R)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hh : ContinuousOn h (Icc 0 R)) (hnn : ∀ t ∈ Icc 0 R, 0 ≤ h t)
    (hΩ : IsOpen Ω) (hsub : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : SmoothWeakOn I (dV I M) Ω p u f)
    (hle : ∀ x ∈ ball o R, h (dist x o) ≤ f (u x))
    (hs : (sphere o R).Nonempty) :
    (∫ t in (0:ℝ)..R, (∫ s in (0:ℝ)..t,
        (weight K s / weight K t) ^ (Module.finrank ℝ E - 1) * h s) ^ (1 / (p - 1))) ≤
      u o - sInf (u '' sphere o R) := by
  exact lemma_2_6_nonneg o hn hp hk hR hRic hh hnn hΩ hsub hu
    (extend_dV hw hΩ hp hu) hle hs

end PLaplace.VolumeTransfer
end
