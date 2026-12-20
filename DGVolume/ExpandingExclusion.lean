module

public import TranslatedBall
public import ExpandingGap

/-! # No finite first zero at the limiting height -/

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

/-- A realization is allowed to change the metric, the model space and
the manifold. Only the fixed-radius neighborhoods have to be realized.
The pair records the scalar and the norm of its gradient. -/
structure BallSolution {X : Type*} (S : Set X) (V : X → ℝ × ℝ)
    (o : X) (m : ℕ) (p K r : ℝ) (f : ℝ → ℝ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  H : Type
  [top : TopologicalSpace H]
  I : ModelWithCorners ℝ E H
  [bnd : I.Boundaryless]
  M : Type
  [metric : MetricSpace M]
  [chart : ChartedSpace H M]
  [manifold : IsManifold I ∞ M]
  [bundle : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [smooth : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [riemannian : IsRiemannianManifold I M]
  [complete : CompleteSpace M]
  [connected : ConnectedSpace M]
  dim : m = Module.finrank ℝ E - 1
  x : M
  u : M → ℝ
  φ : M → X
  center : φ x = o
  subset : MapsTo φ (ball x (2*r)) S
  value : ∀ y ∈ ball x (2*r), V (φ y) = pair I u y
  ric : BonnetMyers.ricciBoundedBelowOn (bundleMetric I M) (ball x r)
    ((m:ℝ) * (-(K^2)))
  smoothU : ContMDiffOn I 𝓘(ℝ) 1 u (ball x (2*r))
  weak : letI : MeasurableSpace M := borel M
         letI : BorelSpace M := ⟨rfl⟩
         SmoothWeakOn I (dV I M) (ball x (2*r)) p u f

variable {m : ℕ} {p b c C K R : ℝ} {d : Problem m p} {D : ℕ → Problem m p}

variable {X : ℕ → Type*} {B : (j : ℕ) → ℕ → Set (X j)}
    {V : (j : ℕ) → X j → ℝ × ℝ} {κ : ℕ → ℝ}

theorem expanding_exclusion (h : Bounds B V d.b p C)
    (hsub : ∀ j N, B j N ⊆ B j (N+10))
    (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hf : ∀ n, ContDiffOn ℝ 1 (D n).f (Ioi 0)) (hslope : slopes D)
    (hK : 0 ≤ K) (hk : K < d.k) (he : ∀ n, (D n).k = d.k)
    (hκ : ∀ n, 0 ≤ κ n) (htop : Tendsto κ atTop (𝓝 K))
    (hbc : d.b < c) (hi : Ioc d.b c ⊆ crossingHeights d)
    (hs : ∀ s ∈ Icc 0 d.b, C * d.b ^ (1/p) < atLevel d c s)
    (hj : ∀ b ∈ Ioc d.b c, ExpandingCharts B V D κ b c)
    {o : ∀ j, X j} (hz : Tendsto (fun j => (V j (o j)).1) atTop (𝓝 d.b))
    (hball : ∀ r > 0, ∃ N, ∀ᶠ j in atTop,
      Nonempty (BallSolution (B j N) (V j) (o j) m p (κ j) r (D j).f)) :
    ∀ t ≥ 0, 0 < d.U t := by
  rcases d.alternative with hall | ⟨R,hR,hzR,hpos,_⟩
  · exact hall.1
  let r := R/2
  have hr : r ∈ Ioo 0 R := ⟨half_pos hR,half_lt_self hR⟩
  obtain ⟨N,hN⟩ := hball r hr.1
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hN
  have ho (j : ℕ) (hj : J ≤ j) : o j ∈ B j N := by
    obtain ⟨A⟩ := hJ j hj
    let _ := A.metric
    rw [← A.center]
    exact A.subset (mem_ball_self (mul_pos two_pos hr.1))
  obtain ⟨j,hj₀,t,_,hh,hvs,ht,hgap⟩ := diagonal_gap h hsub hd hl hf hslope hK hk he hκ
    htop hbc hi hs hj hz ⟨hR,hzR,hpos⟩ hr N J ho
  obtain ⟨A⟩ := hJ j hj₀
  let _ := A.normed
  let _ := A.inner
  let _ := A.finite
  let _ := A.top
  let _ := A.bnd
  let _ := A.metric
  let _ := A.chart
  let _ := A.manifold
  let _ := A.bundle
  let _ := A.smooth
  let _ := A.riemannian
  let _ := A.complete
  let _ := A.connected
  have hm := d.data.dim
  have hn : 2 ≤ Module.finrank ℝ A.E := by have := A.dim; omega
  have hval := A.value A.x (mem_ball_self (mul_pos two_pos hr.1))
  rw [A.center] at hval
  rw [hval] at ht hgap
  exfalso
  apply hgap.not_ge
  apply local_translated (I := A.I) (d := changeHeight (D j) t)
    hn A.dim (hκ j) hr.1 A.ric A.smoothU A.weak hh _ ht
  intro x hx
  have hpt := hvs (A.φ x) (A.subset hx)
  rw [A.value _ hx] at hpt
  exact hpt

end PLaplace.VolumeTransfer
end
