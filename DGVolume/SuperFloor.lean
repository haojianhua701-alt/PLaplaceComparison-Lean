module

public import SmoothResults

@[expose] public section

/-!
# Propagation of the central value to the half ball

For each point different from the center, continuity provides a smaller
sphere on which the function exceeds half its central value. Connectedness
provides a point of this sphere. Annular comparison then gives the same
lower bound, up to a fixed factor, throughout the half ball.
-/

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.WeakRay
open scoped Manifold ContDiff

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u : M → ℝ} {K p R : ℝ} {f : ℝ → ℝ}

local instance superFloorBorel : MeasurableSpace M := borel M
local instance superFloorIsBorel : BorelSpace M := ⟨rfl⟩

theorem super_floor (o : M) (hn : 2 ≤ Module.finrank ℝ E)
    (hp : 1 < p) (hk : 0 ≤ K) (hR : 0 < R) (hKR : K*R ≤ 1)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hAnn : ∀ (K R a r : ℝ), 0 ≤ K → 0 < R → K*R ≤ 1 → 0 < a → a < r → r ≤ R/2 →
      θ ≤ annulusProfile (Module.finrank ℝ E - 1) p K R r /
        annulusProfile (Module.finrank ℝ E - 1) p K R a)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)))
    (hw : SmoothWeakOn I (dV I M) (ball o (2*R)) p u f)
    (hpos : ∀ x ∈ ball o (2*R), 0 < u x) (hf : ∀ s > 0, 0 < f s) :
    ∀ x ∈ ball o (R/2), θ/2 * u o ≤ u x := by
  have hR2 : 0 < 2*R := by positivity
  have ho := hpos o (mem_ball_self hR2)
  have hsub : closedBall o R ⊆ ball o (2*R) :=
    closedBall_subset_ball (by linarith only [hR])
  intro x hx
  by_cases he : x = o
  · subst x
    exact mul_le_of_le_one_left ho.le (by linarith only [hθ1])
  have hdx := dist_pos.mpr he
  have hx' := mem_ball.mp hx
  have hxR := hx'.trans (half_lt_self hR)
  have hc := hu.continuousOn.continuousAt (ball_mem_nhds _ hR2)
  have hnear : {y | u o / 2 < u y} ∈ 𝓝 o := hc.eventually (lt_mem_nhds (half_lt_self ho))
  obtain ⟨ε,hε,hne⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hε hdx)
  obtain ⟨haε,hax⟩ := lt_min_iff.mp ha'
  have hs : (sphere o a).Nonempty := by
    obtain ⟨z,hz⟩ := intermediate_value_univ o x (f := fun y => dist y o)
      (continuous_id.dist continuous_const)
      (show a ∈ Icc (dist o o) (dist x o) by rw [dist_self]; exact ⟨ha.le,hax.le⟩)
    exact ⟨z,mem_sphere.mpr hz⟩
  have hmin : u o / 2 ≤ sInf (u '' sphere o a) := by
    apply le_csInf (hs.image u)
    rintro _ ⟨y,hy,rfl⟩
    have hy' : y ∈ ball o ε := mem_ball.mpr ((mem_sphere.mp hy).trans_lt haε)
    exact (show u o / 2 < u y from hne hy').le
  have hcmp := annulus_comparison_smooth o hn hp hk ha (hax.trans hxR) hRic
    isOpen_ball hsub hu hw (fun y hy => hpos y (hsub hy))
    (fun y hy => hf _ (hpos y (hsub (ball_subset_closedBall hy)))) hs hax hxR
  rw [show θ/2*u o = u o/2*θ by ring]
  exact (mul_le_mul hmin (hAnn _ _ _ _ hk hR hKR ha hax hx'.le) hθ.le
    ((half_pos ho).le.trans hmin)).trans hcmp

end PLaplace.VolumeTransfer
