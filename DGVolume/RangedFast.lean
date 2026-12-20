module

public import RangedCritical
public import RangedEscape

@[expose] public section

/-! # Uniform escape of the critical radial speed on bounded height intervals -/

namespace PLaplace.Phase.Ranged
open Set Filter Topology PLaplace.Existence

/-- For p = m+1 and asymptotically exponential growth, every prescribed
speed is exceeded at all bounded heights of a sufficiently high branch.
The first zero exists, and the bound holds up to that zero uniformly
for all curvature parameters k in the closed interval [0,K]. -/
theorem critical_uniform {m : ℕ} {p K α : ℝ} {f : ℝ → ℝ}
    (hm : 0 < m) (hk : 0 < K) (hp : p = (m:ℝ)+1)
    (hH : Tendsto (Scale.H f p) atTop atTop) (ha : 0 < α)
    (hg : Tendsto (fun s => deriv f s / f s) atTop (𝓝 α))
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s) (a M : ℝ) :
    ∃ B : ℝ, ∀ k ∈ Icc 0 K, ∀ U Y, InitialBranch m p (weight k) f U Y → B ≤ U 0 →
      ∃ R > 0, U R = 0 ∧ (∀ t ∈ Ico 0 R, 0 < U t) ∧
        ∀ t ∈ Icc 0 R, U t ≤ a → M < Y t := by
  obtain ⟨r,hr,B,hB⟩ := critical_escape hm hk hp ha hg hf hpos a M
  obtain ⟨A,hA⟩ := critical_first_zero hm hk hp hH ha hg hf hpos r hr
  refine ⟨max A B,?_⟩
  intro k hkt U Y h h0
  obtain ⟨R,hR,hRr,hz,hu⟩ := hA k hkt U Y h ((le_max_left _ _).trans h0)
  exact ⟨R,hR,hz,hu,hB k hkt U Y h ((le_max_right _ _).trans h0) R hR hRr hz hu⟩

end PLaplace.Phase.Ranged
