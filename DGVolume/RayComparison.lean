module

public import WeakRay
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! # Integrating the radial barrier against the excess of a C¹ function

Only minimizing radii enter the integral. The composite with the whole
geodesic remains C¹, including at the end of the minimizing interval.
-/

noncomputable section
namespace PLaplace.WeakRay
open Set Filter Topology MeasureTheory Existence Bundle Manifold Metric TauCeti.Manifold
open scoped Interval ContDiff Manifold

variable {m : ℕ} {K R p : ℝ} {D h : ℝ → ℝ} {s : Set ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {o : M} {γ : ℝ → M} {Ω : Set M} {u G : M → ℝ}

theorem ray_comparison
    (hp : 1 < p) (hk : 0 ≤ K) (hR : 0 < R) (hs : Initial s)
    (hD : ∀ t ∈ s, 0 ≤ D t)
    (hm : AntitoneOn (fun t => D t / weight K t ^ m) s)
    (hlim : Tendsto (fun t => D t / weight K t ^ m) (𝓝[>] 0) (𝓝 1))
    (hh : ContinuousOn h (Icc 0 R)) (hn : ∀ t ∈ Icc 0 R, 0 ≤ h t)
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hv : ∀ t, ‖mfderiv 𝓘(ℝ) I γ t (1:ℝ)‖ = 1)
    (hl : ∀ t, 0 ≤ t → dist (γ t) o ≤ t) (he : ∀ t ∈ s, dist (γ t) o = t)
    (hΩ : IsOpen Ω) (hsub : closedBall o R ⊆ Ω) (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (b δ : ℝ) (hG : ContinuousOn G (closedBall o R))
    (heq : ∀ x, let r := dist x o
                 let w := max (b - δ * barrier m p K h r - u x) 0
                 let v := speed m p (weight K) h r
                 G x = h r * w ^ 2 - 2 * w * v ^ (p-1) * (δ * v - ‖mgradient I u x‖)) :
    0 ≤ ∫ t in (0:ℝ)..R, s.indicator (fun r => D r * G (γ r)) t := by
  have hmem : MapsTo γ (Icc 0 R) (closedBall o R) :=
    fun t ht => mem_closedBall.mpr ((hl t ht.1).trans ht.2)
  have hd (t : ℝ) (ht : t ∈ Icc 0 R) : ContMDiffAt I 𝓘(ℝ) 1 u (γ t) :=
    hu.contMDiffAt (hΩ.mem_nhds (hsub (hmem ht)))
  have hc (t : ℝ) (ht : t ∈ Icc 0 R) : ContDiffAt ℝ 1 (u ∘ γ) t :=
    contMDiffAt_iff_contDiffAt.mp ((hd t ht).comp t ((hγ.of_le (by simp : 1 ≤ ∞)) t))
  have hc' : ContinuousOn (deriv (u ∘ γ)) (Icc 0 R) :=
    fun t ht => ((hc t ht).derivWithin (m := 0) le_rfl).continuousAt.continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt (u ∘ γ) (deriv (u ∘ γ) t) t :=
    ((hc t (Ioo_subset_Icc_self ht)).differentiableAt (by simp)).hasDerivAt
  have hb (t : ℝ) (ht : t ∈ Icc 0 R) :
      |deriv (u ∘ γ) t| ≤ ‖mgradient I u (γ t)‖ :=
    Segment.along_unit_curve (hγ.mdifferentiable (by simp) t) (by rw [curveVelocity_apply]; exact hv t)
      ((hd t ht).mdifferentiableAt (by simp))
  obtain ⟨h1,h2⟩ := weak_excess hp hk hR hs zero_le_one hD hm hlim hh hn
    (fun t ht => (hc t ht).continuousAt.continuousWithinAt) hc' hder b δ
  have h3 := cut_integrable hk hR hs zero_le_one hD hm hlim
    (hG.comp hγ.continuous.continuousOn hmem)
  refine h2.trans (intervalIntegral.integral_mono_on hR.le h1 h3 ?_)
  intro t ht
  by_cases hst : t ∈ s
  · rw [indicator_of_mem hst, indicator_of_mem hst, heq]
    dsimp only
    rw [he t hst]
    apply mul_le_mul_of_nonneg_left _ (hD t hst)
    let v := speed m p (weight K) h t
    let w := max (b - δ * barrier m p K h t - u (γ t)) 0
    obtain ⟨hnv,hv'⟩ := (barrier_spec m hp hk hR hh hn).2.2.1 t ht
    rw [← hv']
    have ha : 0 ≤ 2 * w * v ^ (p-1) :=
      mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (Real.rpow_nonneg hnv _)
    have hy := (abs_le.mp (hb t ht)).1
    have hz := mul_le_mul_of_nonneg_left hy ha
    change h t * w ^ 2 + v ^ (p-1) * (2*w * (-(δ*v) - deriv (u ∘ γ) t)) ≤
      h t * w ^ 2 - 2*w*v ^ (p-1) * (δ*v - ‖mgradient I u (γ t)‖)
    linarith only [hz]
  · rw [indicator_of_notMem hst,indicator_of_notMem hst]

end PLaplace.WeakRay
end
