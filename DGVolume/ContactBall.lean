module

public import BallComparison
public import StrictBarrier
public import ManifoldObstruction

/-! # Two applications of the integral comparison -/

@[expose] public section

noncomputable section
namespace PLaplace.VolumeTransfer
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Comparison
open PLaplace.Existence PLaplace.WeakRay PLaplace.PolarIntegral
open scoped Manifold ContDiff ENNReal NNReal Interval

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
  {u G : M → ℝ} {Ω : Set M} {K p R : ℝ} {f h : ℝ → ℝ}

local instance cbBorel : MeasurableSpace M := borel M
local instance cbIsBorel : BorelSpace M := ⟨rfl⟩

open PLaplace.Phase

variable {U Y : ℝ → ℝ} {k : ℝ}

/-- A branch of strictly more negative curvature and the same central
height cannot lie below the solution throughout a closed ball. This is
the strict inequality used at the end of the exclusion argument. -/
theorem strict_crossing (o : M) (hn : 2 ≤ Module.finrank ℝ E)
    (hk : 0 ≤ K) (hkk : K < k) (hR : 0 < R)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hΩ : IsOpen Ω) (hsub : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hw : WeakOn I (dV I M) Ω p u f) (hs : (sphere o R).Nonempty)
    (h : InitialBranch (Module.finrank ℝ E - 1) p (weight k) f U Y)
    (hU : ∀ t ∈ Icc 0 R, 0 < U t) (h0 : u o = U 0) :
    ∃ x ∈ closedBall o R, u x < U (dist x o) := by
  by_contra! he
  have ht (x : M) (hx : x ∈ closedBall o R) : 0 < U (dist x o) :=
    hU _ ⟨dist_nonneg,mem_closedBall.mp hx⟩
  have ht' (x : M) (hx : x ∈ closedBall o R) := (ht x hx).trans_le (he x hx)
  have hmin : U R ≤ sInf (u '' sphere o R) := by
    apply le_csInf (hs.image u)
    rintro _ ⟨x,hx,rfl⟩
    simpa only [mem_sphere.mp hx] using he x (sphere_subset_closedBall hx)
  have hc : ContinuousOn (f ∘ U) (Icc 0 R) :=
    h.fc.comp (h.cu.mono Icc_subset_Ici_self) (fun t ht' => hU t ht')
  have hh := lemma_2_6 o hn h.hp hk hR hRic hc (fun t ht' => (h.fpos _ (hU t ht')).le)
    hΩ hsub hu hw (fun x hx => h.fpos _ (ht' x (ball_subset_closedBall hx)))
    (fun x hx => h.fmono (ht x (ball_subset_closedBall hx)) (ht' x (ball_subset_closedBall hx))
      (he x (ball_subset_closedBall hx))) hs
  rw [← barrier_eq_double_integral, h0] at hh
  exact (barrier_branch_strict h hk hkk hR hU).not_ge (hh.trans (sub_le_sub_left hmin _))

/-- Discharge the full ball hypothesis of the contact argument in the
companion directly from the metric Ricci bound and the weak equation. -/
theorem ballComparison_of_ricci (hn : 2 ≤ Module.finrank ℝ E)
    (hp : 1 < p) (hk : 0 < K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hf : ∀ x, 0 < f (u x))
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : WeakOn I (dV I M) univ p u f) :
    PLaplace.Segment.BallComparison (Module.finrank ℝ E - 1) p K f u := by
  intro o R hR q hq hmin g hg hgn hl
  rw [← PLaplace.Segment.sphere_frontier (I := I) o hR] at hq hmin
  have he : IsLeast (u '' sphere o R) (u q) := by
    refine ⟨mem_image_of_mem u hq,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hmin hx
  rw [← barrier_eq_ballIntegral _ _ hk, barrier_eq_double_integral, ← he.csInf_eq]
  exact lemma_2_6 o hn hp hk.le hR (BonnetMyers.ricciBoundedBelowOn_of_global hRic)
    hg hgn isOpen_univ (subset_univ _) hd.contMDiffOn hw
    (fun x _ => hf x) (fun x hx => hl x (ball_subset_closedBall hx)) ⟨q,hq⟩

/-- The only comparison inputs here are the range and two-point conclusions
from the preceding propositions. This is a downstream use of those results. -/
theorem regular_contact_of_distance {o : M}
    (hn : 2 ≤ Module.finrank ℝ E) (hk : 0 < K)
    (hRic : BonnetMyers.RicciBoundedBelow (bundleMetric I M)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hd : ContMDiff I 𝓘(ℝ) 1 u) (hw : WeakOn I (dV I M) univ p u f)
    (h : Radial (Module.finrank ℝ E - 1) p (Flux.S K) f U Y)
    (hrange : ∀ x, u x ∈ Ioc 0 (U 0))
    (hcomp : ∀ x y, |radius U (u x) - radius U (u y)| ≤ dist x y)
    (he : u o = U 0 ∨ ‖mgradient I u o‖ = Y (radius U (u o))) :
    ∃ x : M, 0 < ‖mgradient I u x‖ ∧ ‖mgradient I (radius U ∘ u) x‖ = 1 := by
  have hu (x : M) := (hrange x).1
  have hf (x : M) := h.fpos _ (hu x)
  have : Nontrivial M := by
    by_contra htr
    have hsub := not_nontrivial_iff_subsingleton.mp htr
    exact (hf o).not_ge (no_positive_minimum hn hk.le hRic h.hp hu hd hw
      (c := f (u o)) (fun x => le_of_eq (congrArg (fun y => f (u y)) (hsub.allEq o x))))
  exact PLaplace.Segment.regular_contact h hk (hd.mdifferentiable (by simp)) hrange hcomp
    (ballComparison_of_ricci hn h.hp hk hRic hf hd hw) he

end PLaplace.VolumeTransfer
end
