module

public import ContinuationSharp
public import ContactBall
public import BallSpheres
public import SmoothResults

/-! # Translated comparison on a single ball without a global gradient bound -/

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

local instance transBorel : MeasurableSpace M := borel M
local instance transIsBorel : BorelSpace M := ⟨rfl⟩


omit [ConnectedSpace M] in
/-- A localized mean value estimate along a minimizing geodesic. -/
theorem center_segment {v : M → ℝ} {o q : M} {r : ℝ}
    (hq : q ∈ closedBall o r)
    (hv : ∀ x ∈ closedBall o r, MDifferentiableAt I 𝓘(ℝ) v x ∧ ‖mgradient I v x‖ ≤ 1) :
    |v q - v o| ≤ dist q o := by
  by_cases ho : o = q
  · simp [ho]
  have hR := dist_pos.mpr ho
  obtain ⟨γ,h0,hend,hγ,hunit,hs⟩ := unit_segment (I := I) hR rfl
  have hmem (t : ℝ) (ht : t ∈ Icc 0 (dist o q)) : γ t ∈ closedBall o r := by
    have hd := hs t ht 0 (left_mem_Icc.mpr hR.le)
    rw [h0,sub_zero,abs_of_nonneg ht.1] at hd
    rw [mem_closedBall,hd]
    exact ht.2.trans ((dist_comm o q).trans_le (mem_closedBall.mp hq))
  have hd (t : ℝ) (ht : t ∈ Icc 0 (dist o q)) : DifferentiableAt ℝ (v ∘ γ) t :=
    (hasDerivAt_comp_curve (hv _ (hmem _ ht)).1 (hasMFDerivAt_curveVelocity (hγ t))).differentiableAt
  obtain ⟨t,htr,ht⟩ := exists_hasDerivAt_eq_slope (v ∘ γ) (deriv (v ∘ γ)) hR
    (fun s hs' => (hd s hs').continuousAt.continuousWithinAt)
    (fun s hs' => (hd s (Ioo_subset_Icc_self hs')).hasDerivAt)
  obtain ⟨hm,hg⟩ := hv _ (hmem t (Ioo_subset_Icc_self htr))
  have hb := (along_unit_curve (hγ t) (hunit t) hm).trans hg
  rw [ht,comp_apply,comp_apply,h0,hend,sub_zero,abs_div,abs_of_pos hR,div_le_iff₀ hR,
    one_mul,dist_comm] at hb
  exact hb

theorem local_translated {o : M} {r t : ℝ} {d : Problem m p}
    (hn : 2 ≤ Module.finrank ℝ E) (hdim : m = Module.finrank ℝ E - 1)
    (hk : 0 ≤ K) (hr : 0 < r)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o r)
      ((m:ℝ) * (-(K^2))))
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*r)))
    (hw : SmoothWeakOn I (dV I M) (ball o (2*r)) p u d.f)
    (h : hits d t)
    (hint : ∀ x ∈ ball o (2*r), u x ∈ Ioo 0 d.b ∧
        (‖mgradient I u x‖ / d.speedAt t (u x))^2 < 1)
    (ht : invFunOn d.U (Icc 0 t) (u o) + r < t) :
    let τ := invFunOn d.U (Icc 0 t) (u o)
    barrier m p K (fun y => d.f (d.U (τ+y))) r ≤ u o - d.U (τ+r) := by
  subst m
  have hr' : r < 2*r := by linarith
  have hsub : closedBall o r ⊆ ball o (2*r) := closedBall_subset_ball hr'
  let τ := invFunOn d.U (Icc 0 t) (u o)
  let v := invFunOn d.U (Icc 0 t) ∘ u
  have h0 : 0 ≤ τ := (inverse_regular h (hint o (mem_ball_self (by positivity))).1).1.1.le
  have hinc (y : ℝ) (hy : y ∈ Icc 0 r) : τ+y ∈ Ico 0 t :=
    ⟨add_nonneg h0 hy.1,(add_le_add le_rfl hy.2).trans_lt ht⟩
  have hlocal (x : M) (hx : x ∈ closedBall o r) :
      MDifferentiableAt I 𝓘(ℝ) v x ∧ ‖mgradient I v x‖ ≤ 1 := by
    obtain ⟨hi,hq⟩ := hint _ (hsub hx)
    obtain ⟨hd,he⟩ := gradient_finite h
      ((hu.contMDiffAt (isOpen_ball.mem_nhds (hsub hx))).mdifferentiableAt one_ne_zero) hi
    exact ⟨hd,he.trans_le (by nlinarith)⟩
  have hlow (x : M) (hx : x ∈ closedBall o r) : d.U (τ + dist x o) ≤ u x := by
    obtain ⟨hi,he,_⟩ := inverse_regular h (hint x (hsub hx)).1
    have hh := (le_abs_self _).trans (center_segment hx hlocal)
    have hle := sub_le_iff_le_add'.mp hh
    exact ((strict_decrease d.branch d.data.hc d.data.hs h.2.2).antitoneOn
      (Ioo_subset_Icc_self hi)
      (Ico_subset_Icc_self (hinc _ ⟨dist_nonneg,mem_closedBall.mp hx⟩)) hle).trans_eq he
  have hf (x : M) (hx : x ∈ ball o (2*r)) : 0 < d.f (u x) :=
    d.data.hfpos _ (hint x hx).1.1
  have hs := ball_sphere_nonempty o hr hu hw hf hr hr'
  have hmin : d.U (τ+r) ≤ sInf (u '' sphere o r) := by
    apply le_csInf (hs.image u)
    rintro _ ⟨x,hx,rfl⟩
    simpa only [mem_sphere.mp hx] using hlow x (sphere_subset_closedBall hx)
  have hc : ContinuousOn (fun y => d.f (d.U (τ+y))) (Icc 0 r) :=
    d.data.hf.comp (d.cont.comp (continuousOn_const.add continuousOn_id)
      (fun _ hy => (hinc _ hy).1)) (fun _ hy => (h.2.2 _ (hinc _ hy)).le)
  have hb := lemma_2_6_smooth o hn d.data.hp hk hr hRic hc
    (fun y hy => (d.data.hfpos _ (h.2.2 _ (hinc y hy))).le)
    isOpen_ball hsub hu hw (fun x hx => hf x (hsub (ball_subset_closedBall hx)))
    (fun x hx => d.data.hfm (h.2.2 _ (hinc _ ⟨dist_nonneg,(mem_ball.mp hx).le⟩)).le
      (hint x (hsub (ball_subset_closedBall hx))).1.1.le (hlow x (ball_subset_closedBall hx))) hs
  rw [← barrier_eq_double_integral] at hb
  exact hb.trans (sub_le_sub_left hmin _)

end PLaplace.VolumeTransfer
end
