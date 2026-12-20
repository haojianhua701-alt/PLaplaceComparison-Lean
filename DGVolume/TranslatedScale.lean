module

public import TranslatedBall
public import BarrierScale

/-! # Scaled local comparison in the original metric, including zero Ricci parameter -/

@[expose] public section
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.Existence PLaplace.WeakRay PLaplace.PolarIntegral PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide PLaplace.Hyperbolic PLaplace.Continuation
open Function PLaplace.Segment
open scoped Manifold ContDiff ENNReal NNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u : M → ℝ} {K p l : ℝ} {m : ℕ} {f : ℝ → ℝ}

local instance scaleBorel : MeasurableSpace M := borel M
local instance scaleIsBorel : BorelSpace M := ⟨rfl⟩


theorem local_scaled {o : M} {r μ t : ℝ} {d : Problem m p}
    (hn : 2 ≤ Module.finrank ℝ E) (hdim : m = Module.finrank ℝ E - 1)
    (hk : 0 ≤ K) (hr : 0 < r) (hm : 0 < μ)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o (r/μ))
      ((m:ℝ) * (-(K^2))))
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*r/μ)))
    (hw : WeakOn I (dV I M) (ball o (2*r/μ)) p u (fun s => μ^p*d.f s))
    (h : hits d t)
    (hint : ∀ x ∈ ball o (2*r/μ), u x ∈ Ioo 0 d.b ∧
        (‖mgradient I u x‖ / μ / d.speedAt t (u x))^2 < 1)
    (ht : invFunOn d.U (Icc 0 t) (u o) + r < t) :
    let τ := invFunOn d.U (Icc 0 t) (u o)
    barrier m p (K/μ) (fun y => d.f (d.U (τ+y))) r ≤ u o - d.U (τ+r) := by
  subst m
  have hr₁ := div_pos hr hm
  have hr' : r/μ < 2*r/μ := by rw [mul_div_assoc]; linarith
  have hsub : closedBall o (r/μ) ⊆ ball o (2*r/μ) := closedBall_subset_ball hr'
  let τ := invFunOn d.U (Icc 0 t) (u o)
  let v := invFunOn d.U (Icc 0 t) ∘ u
  let z := (fun y => y/μ) ∘ v
  have h0 : 0 ≤ τ := (inverse_regular h (hint o (mem_ball_self (by positivity))).1).1.1.le
  have hinc (y : ℝ) (hy : y ∈ Icc 0 r) : τ+y ∈ Ico 0 t :=
    ⟨add_nonneg h0 hy.1,(add_le_add le_rfl hy.2).trans_lt ht⟩
  have hlocal (x : M) (hx : x ∈ closedBall o (r/μ)) :
      MDifferentiableAt I 𝓘(ℝ) z x ∧ ‖mgradient I z x‖ ≤ 1 := by
    obtain ⟨hi,hq⟩ := hint _ (hsub hx)
    obtain ⟨hd,he⟩ := gradient_finite h
      ((hu.contMDiffAt (isOpen_ball.mem_nhds (hsub hx))).mdifferentiableAt one_ne_zero) hi
    have hdiv : HasDerivAt (fun y => y/μ) (1/μ) (v x) := (hasDerivAt_id' _).div_const _
    refine ⟨hdiv.differentiableAt.mdifferentiableAt.comp x hd,?_⟩
    unfold z
    rw [mgradient_comp_hasDerivAt hdiv hd,norm_smul,Real.norm_of_nonneg (by positivity)]
    change 1/μ * ‖mgradient I (invFunOn d.U (Icc 0 t) ∘ u) x‖ ≤ 1
    rw [he,show 1/μ * (‖mgradient I u x‖ / d.speedAt t (u x)) =
      ‖mgradient I u x‖ / μ / d.speedAt t (u x) by ring]
    nlinarith
  have hscale (y : ℝ) (hy : y ∈ Icc 0 (r/μ)) : μ*y ∈ Icc 0 r :=
    ⟨mul_nonneg hm.le hy.1,(le_div_iff₀' hm).mp hy.2⟩
  have hlow (x : M) (hx : x ∈ closedBall o (r/μ)) :
      d.U (τ + μ * dist x o) ≤ u x := by
    obtain ⟨hi,he,_⟩ := inverse_regular h (hint x (hsub hx)).1
    have hh := (le_abs_self _).trans (center_segment hx hlocal)
    change v x / μ - τ / μ ≤ dist x o at hh
    rw [← sub_div,div_le_iff₀' hm] at hh
    exact ((strict_decrease d.branch d.data.hc d.data.hs h.2.2).antitoneOn
      (Ioo_subset_Icc_self hi)
      (Ico_subset_Icc_self (hinc _ (hscale _ ⟨dist_nonneg,mem_closedBall.mp hx⟩)))
      (sub_le_iff_le_add'.mp hh)).trans_eq he
  have hf (x : M) (hx : x ∈ ball o (2*r/μ)) : 0 < μ^p*d.f (u x) :=
    mul_pos (Real.rpow_pos_of_pos hm _) (d.data.hfpos _ (hint x hx).1.1)
  have hw' : SmoothWeakOn I (dV I M) (ball o (2*r/μ)) p u (fun s => μ^p*d.f s) := by
    intro φ hφ hc hs
    refine hw φ ⟨hc,hs,?_⟩
    intro g y _ hg
    have htest : ContDiffAt ℝ 1 (φ ∘ g) y :=
      contMDiffAt_iff_contDiffAt.mp ((hφ.contMDiffAt.of_le (by simp)).comp y hg)
    exact htest.exists_lipschitzOnWith
  have hs : (sphere o (r/μ)).Nonempty := by
    rw [mul_div_assoc] at hu hw' hf hr'
    exact ball_sphere_nonempty o hr₁ hu hw' hf hr₁ hr'
  have hmin : d.U (τ+r) ≤ sInf (u '' sphere o (r/μ)) := by
    apply le_csInf (hs.image u)
    rintro _ ⟨x,hx,rfl⟩
    simpa only [mem_sphere.mp hx,mul_div_cancel₀ _ hm.ne'] using hlow x (sphere_subset_closedBall hx)
  let G := fun y => d.f (d.U (τ+y))
  have hc : ContinuousOn G (Icc 0 r) :=
    d.data.hf.comp (d.cont.comp (continuousOn_const.add continuousOn_id)
      (fun _ hy => (hinc _ hy).1)) (fun _ hy => (h.2.2 _ (hinc _ hy)).le)
  have hc' : ContinuousOn (fun y => μ^p * G (μ*y)) (Icc 0 (r/μ)) :=
    continuousOn_const.mul (hc.comp (continuousOn_const.mul continuousOn_id) hscale)
  have hnn (y : ℝ) (hy : y ∈ Icc 0 r) : 0 ≤ G y := (d.data.hfpos _ (h.2.2 _ (hinc y hy))).le
  have hb := lemma_2_6_smooth o hn d.data.hp hk hr₁ hRic hc'
    (fun y hy => mul_nonneg (Real.rpow_nonneg hm.le _) (hnn _ (hscale y hy)))
    isOpen_ball hsub hu hw' (fun x hx => hf x (hsub (ball_subset_closedBall hx)))
    (fun x hx => mul_le_mul_of_nonneg_left (d.data.hfm
      (h.2.2 _ (hinc _ (hscale _ ⟨dist_nonneg,(mem_ball.mp hx).le⟩))).le
      (hint x (hsub (ball_subset_closedBall hx))).1.1.le (hlow x (ball_subset_closedBall hx)))
      (Real.rpow_nonneg hm.le _)) hs
  rw [← barrier_eq_double_integral] at hb
  exact (barrier_scale _ d.data.hp hk hr hm hnn).trans_le (hb.trans (sub_le_sub_left hmin _))

end PLaplace.VolumeTransfer
end
