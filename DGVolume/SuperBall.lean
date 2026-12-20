module

public import SuperAnnulus
public import SuperFloor
public import BallSpheres
public import ConstantBarrier

/-! # The height estimate on balls for p above the dimension -/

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

local instance superHeightBorel : MeasurableSpace M := borel M
local instance superHeightIsBorel : BorelSpace M := ⟨rfl⟩


/-- Scalar data defining a bound independent of the manifold and K. -/
def HeightData (m : ℕ) (p R : ℝ) (f : ℝ → ℝ) (D : ℝ) : Prop :=
  ∃ θ > 0, θ ≤ 1 ∧
    (∀ (k r a t : ℝ), 0 ≤ k → 0 < r → k*r ≤ 1 → 0 < a → a < t → t ≤ r/2 →
      θ ≤ annulusProfile m p k r t / annulusProfile m p k r a) ∧
    ∀ k ≥ 0, k*R ≤ 1 → ∀ b > 0,
      barrier m p k (fun _ => f (θ/2*b)) (R/2) ≤ b → b ≤ D

def superConstant (m : ℕ) (p R : ℝ) (f : ℝ → ℝ) :=
  Classical.epsilon (HeightData m p R f)

theorem superConstant_spec {m : ℕ} (hm : 0 < m) (hp : (m:ℝ)+1 < p) (hR : 0 < R)
    (hf : ∀ s > 0, 0 < f s) (hH : Tendsto (Scale.H f p) atTop atTop) :
    HeightData m p R f (superConstant m p R f) := by
  have hp' : 1 < p := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨θ,hθ,hθ',hA⟩ := super_annulus m p hp
  obtain ⟨D,hD⟩ := constant_barrier_bound hm hp' hR (half_pos hθ) hH hf
  exact Classical.epsilon_spec (show ∃ D, HeightData m p R f D from
    ⟨D,θ,hθ,hθ',hA,hD⟩)

/-- Proposition 3.11, the case p > n. This proof uses annular comparison
and the integral inequality on the half ball with constant forcing. -/
theorem proposition_3_11_super (o : M) (hn : 2 ≤ Module.finrank ℝ E)
    (hp : (Module.finrank ℝ E : ℝ) < p)
    (hk : 0 ≤ K) (hR : 0 < R) (hKR : K * R ≤ 1)
    (hRic : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(K^2))))
    (hf : ∀ s > 0, 0 < f s) (hmono : MonotoneOn f (Ioi 0))
    (hH : Tendsto (Scale.H f p) atTop atTop)
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u (ball o (2*R)))
    (hw : SmoothWeakOn I (dV I M) (ball o (2*R)) p u f)
    (hpos : ∀ x ∈ ball o (2*R), 0 < u x) :
    u o ≤ superConstant (Module.finrank ℝ E - 1) p R f := by
  let m := Module.finrank ℝ E - 1
  have hm : 0 < m := by unfold m; omega
  have hm' : (m:ℝ)+1 < p := by
    unfold m
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
    exact hp
  have hp' : 1 < p := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨θ,hθ,hθ1,hAnn,hD⟩ := superConstant_spec hm hm' hR hf hH
  have hlow := super_floor o hn hp' hk hR hKR hθ hθ1 hAnn hRic hu hw hpos hf
  have hR' : R/2 < 2*R := by linarith
  have hsub : closedBall o (R/2) ⊆ ball o (2*R) := closedBall_subset_ball hR'
  have hpos' (x : M) (hx : x ∈ ball o (2*R)) := hf _ (hpos _ hx)
  have hs := ball_sphere_nonempty o hR hu hw hpos' (half_pos hR) hR'
  have hb := hpos o (mem_ball_self (by positivity))
  have hθb := mul_pos (half_pos hθ) hb
  apply hD K hk hKR (u o) hb
  have hi := BonnetMyers.ricciBoundedBelowOn_mono
    (ball_subset_ball (show R/2 ≤ R by linarith)) hRic
  have hJ := lemma_2_6_smooth (h := fun _ => f (θ/2 * u o)) o hn hp' hk (half_pos hR)
    hi continuousOn_const (fun _ _ => (hf _ hθb).le) isOpen_ball hsub hu hw
    (fun x hx => hpos' _ (hsub (ball_subset_closedBall hx)))
    (fun x hx => hmono hθb (hpos _ (hsub (ball_subset_closedBall hx))) (hlow _ hx)) hs
  have hl : 0 ≤ sInf (u '' sphere o (R/2)) := by
    apply le_csInf (hs.image u)
    rintro _ ⟨x,hx,rfl⟩
    exact (hpos _ (hsub (sphere_subset_closedBall hx))).le
  rw [barrier_eq_double_integral]
  exact hJ.trans (sub_le_self _ hl)

end PLaplace.VolumeTransfer
end
