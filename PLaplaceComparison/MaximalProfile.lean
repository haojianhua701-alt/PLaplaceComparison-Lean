module

public import PLaplaceComparison.HeightCases

@[expose] public section


/-! # The extremal central value in all growth regimes of Lemma 4.2 -/
namespace PLaplace.Manuscript
open Set Filter Topology Existence Flux

variable {m : ℕ} {p K l : ℝ} {f : ℝ → ℝ}

theorem lemma_4_2 (hm : 0 < m) (hp : 1 < p) (hk : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0))
    (hlim : Tendsto (fun s => f s / s^(p-1)) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hg : (∃ σ L : ℝ, 0 ≤ σ ∧ (∀ s > σ, s * deriv f s ≤ L * f s) ∧
        (p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)) ∨
      (p = (m:ℝ)+1 ∧ ∃ α > 0, Tendsto (fun s => deriv f s / f s) atTop (𝓝 α)) ∨
      (m:ℝ)+1 < p) :
    ∀ k ≥ K, (∃ b > 0, Ioo 0 b ⊆ admissible m p f k) ∧
      IsGreatest (admissible m p f k) (sSup (admissible m p f k)) ∧
      ∀ ε > 0, ∀ᶠ t in 𝓝[Ici K] k, sSup (admissible m p f t) < sSup (admissible m p f k) + ε := by
  apply maximal_height_of_bound hm hp hk hf hpos hfm hlim hle hO
  rcases hg with ⟨σ,L,hs,hd,hsub⟩ | ⟨he,α,ha,hg'⟩ | hgt
  · exact growth_height_bound hm hp hk hf hpos hfm ht hs hd hsub
  · exact Hyperbolic.critical_height_bound hm hk he ht ha hg' hf hpos
  exact Hyperbolic.super_height_bound hk hgt ht

/-- The radial conclusions of Proposition 4.10. This includes construction of
the maximizing profile. Comparing arbitrary manifold solutions with it is a
separate PDE question. -/
theorem extremal_limits (hm : 0 < m) (hp : 1 < p) (hk : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0))
    (hlim : Tendsto (fun s => f s / s^(p-1)) (𝓝[>] 0) (𝓝 l))
    (hl : 0 ≤ l) (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hg : (∃ σ L : ℝ, 0 ≤ σ ∧ (∀ s > σ, s * deriv f s ≤ L * f s) ∧
        (p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)) ∨
      (p = (m:ℝ)+1 ∧ ∃ α > 0, Tendsto (fun s => deriv f s / f s) atTop (𝓝 α)) ∨
      (m:ℝ)+1 < p) :
    ∃ U Y, Radial m p (S K) f U Y ∧ U 0 = sSup (admissible m p f K) ∧
      ∃ α : ℝ, IsGreatest {x : ℝ | 0 ≤ x ∧
        l + (p-1) * x^p - (m:ℝ)*K*x^(p-1) = 0} α ∧
        Tendsto (fun t => |deriv U t| / U t) atTop (𝓝 α) ∧
        Tendsto (fun r => |deriv U r| ^ p / (U 0 - U r)) (𝓝[>] 0)
          (𝓝 (p * f (U 0) / (((m:ℝ)+1)*(p-1)))) ∧
        IsLeast {B : ℝ | ∀ t > 0, |deriv U t| / U t ≤ B}
          (sSup ((fun t => |deriv U t| / U t) '' Ioi (0:ℝ))) := by
  have hgreat := (lemma_4_2 hm hp hk hf hpos hfm hlim hle hO ht hg K le_rfl).2.1
  obtain ⟨U,Y,h,h0⟩ := hgreat.1
  rw [weight_hyperbolic hk] at h
  refine ⟨U,Y,h,h0,Hyperbolic.proposition_4_10_positive_source h hk hl hf hlim hle ?_⟩
  intro V Z hv
  rw [h0]
  exact hgreat.2 ⟨V,Z,by rw [weight_hyperbolic hk]; exact hv,rfl⟩

end PLaplace.Manuscript
