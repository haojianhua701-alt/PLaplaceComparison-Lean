module

public import LocalDropSelection

/-! # The uniform center estimate on arbitrary relatively interior balls -/
@[expose] public section
noncomputable section
namespace PLaplace.Selection
open Set Filter Topology Metric Existence

def CenterControl (m : ℕ) (p χ C a b L A₀ β Q : ℝ) : Prop :=
  ∀ {X : Type*} [MetricSpace X] {K R D σ : ℝ} {u G : X → ℝ} {f : ℝ → ℝ}
    {Ω : Set X} {y : X},
    ManifoldData m p χ C a b K u G f Ω → TailControl f σ L →
    ContDiffOn ℝ 1 f (Ioi 0) → 0 < R → 0 ≤ K → 0 ≤ D → closedBall y R ⊆ Ω →
    (∀ s ∈ Ioc 0 σ, factor f p s ≤ D) →
    (∀ s > σ, ∀ t ≥ s, Scale.H f p t / Scale.H f p s ≤ A₀ * (t / s)^β) →
    (p < (m:ℝ)+1 → ∀ s > σ,
      s*f s ≤ (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x)) →
    factor f p (u y) ≤ Q * (R⁻¹+K+D)

end PLaplace.Selection
end
