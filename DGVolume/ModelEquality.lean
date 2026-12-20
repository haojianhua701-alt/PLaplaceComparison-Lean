module

public import HyperbolicEquality

/-! # The converse in the equality statement of Theorem 1.3 -/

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
open PLaplace.Rigidity PLaplace.Flux
open DifferentialGeometry.Geometry.Curvature
open scoped InnerProductSpace Manifold ContDiff ENNReal NNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u : M → ℝ} {K p l : ℝ} {m : ℕ} {f : ℝ → ℝ}


open PLaplace.Normal

omit [CompleteSpace M] [ConnectedSpace M] in
/-- In global geodesic polar coordinates, a radial profile realizes equality.
No information about the gradient of the solution or its regular set is used. -/
theorem model_realizes {U Y : ℝ → ℝ} {o : M} (hk : 0 < K)
    (h : Radial m p (S K) f U Y) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (e : Diffeomorph 𝓘(ℝ,E) I E M ∞)
    (he : ∀ z : E, dist o (e z) = ‖z‖)
    (hs : ∀ θ : E, ‖θ‖ = 1 → ∀ t : ℝ, 0 < t →
      ‖curveVelocity I (fun r : ℝ => e (r • θ)) t‖ = 1)
    (hr : ∀ x : M, u x = U (dist o x)) :
    u o = U 0 ∧ ∀ x : M, ‖mgradient I u x‖ = Y (radius U (u x)) := by
  have ho : u o = U 0 := by rw [hr,dist_self]
  have hi := Hyperbolic.decreasing h hk
  have hu0 (x : M) : u x ∈ Ioc 0 (U 0) := by
    rw [hr]
    exact ⟨h.pos _ dist_nonneg,hi.antitoneOn le_rfl dist_nonneg dist_nonneg⟩
  let v := radius U ∘ u
  have hv (x : M) : v x = dist o x := by
    obtain ⟨ha,hb⟩ := radius_right (hu0 x) h.cu (tendsto_zero h hk)
    exact hi.injOn ha dist_nonneg (hb.trans (hr x))
  refine ⟨ho,fun x => ?_⟩
  change ‖mgradient I u x‖ = Y (v x)
  by_cases hx : x = o
  · subst x
    have hmax : IsLocalMax (u ∘ (extChartAt I o).symm) (extChartAt I o o) := by
      filter_upwards with y
      rw [Function.comp_apply,Function.comp_apply,
        (extChartAt I o).left_inv (mem_extChartAt_source o),ho]
      exact (hu0 _).2
    have hz : mgradient I u o = 0 := by
      by_contra hh
      exact chart_scalar_regular o u hh hmax.fderiv_eq_zero
    rw [hz,norm_zero,hv,dist_self,h.pole]
  have ht := dist_pos.mpr (Ne.symm hx)
  have hux : u x ∈ Ioo 0 (U 0) := by
    rw [hr]
    exact ⟨h.pos _ ht.le,hi le_rfl ht.le ht⟩
  have du := (hu x).mdifferentiableAt one_ne_zero
  have dv : MDifferentiableAt I 𝓘(ℝ) v x :=
    ((Green.radius_derivative h hk hux).differentiableAt.mdifferentiableAt).comp x du
  have hle : ‖mgradient I v x‖ ≤ 1 := by
    apply Segment.gradient_le_one dv
    intro y z
    rw [hv,hv,dist_comm o y,dist_comm o z]
    exact abs_dist_sub_le y z o
  let t := dist o x
  let θ := t⁻¹ • e.symm x
  have hθ : ‖θ‖ = 1 := by
    have hn : ‖e.symm x‖ = t := by
      change ‖e.symm x‖ = dist o x
      rw [← he,e.apply_symm_apply]
    rw [show θ = t⁻¹ • e.symm x from rfl,norm_smul,hn,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      inv_mul_cancel₀ ht.ne']
  let γ := fun r : ℝ => e (r • θ)
  have hγ : γ t = x := by
    change e (t • t⁻¹ • e.symm x) = x
    rw [smul_inv_smul₀ ht.ne',e.apply_symm_apply]
  have hd : ContMDiff 𝓘(ℝ) I ∞ γ := e.contMDiff.comp (contMDiff_id.smul contMDiff_const)
  have hdv : MDifferentiableAt I 𝓘(ℝ) v (γ t) := by rwa [hγ]
  have hlow := Segment.along_unit_curve ((hd t).mdifferentiableAt (by norm_num))
    (hs θ hθ t ht) hdv
  change |deriv (v ∘ γ) t| ≤ ‖mgradient I v (γ t)‖ at hlow
  have heq : v ∘ γ =ᶠ[𝓝 t] fun r : ℝ => r := by
    filter_upwards [lt_mem_nhds ht] with r hr'
    change v (e (r • θ)) = r
    rw [hv,he,norm_smul,hθ,mul_one,Real.norm_of_nonneg hr'.le]
  rw [heq.deriv_eq,(hasDerivAt_id' t).deriv,abs_one,hγ] at hlow
  have hunit : ‖mgradient I v x‖ = 1 := le_antisymm hle hlow
  have hr' : ‖mgradient I v x‖ = ‖mgradient I u x‖ / Y (v x) :=
    Intrinsic.green_radius_norm h hk du hux
  have hy := Hyperbolic.speed_pos h hk (show 0 < v x from ht.trans_eq (hv x).symm)
  exact (div_eq_one_iff_eq hy.ne').mp (hr'.symm.trans hunit)

end PLaplace.VolumeTransfer
end
