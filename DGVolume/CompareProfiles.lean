module

public import LimitProfiles

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

variable {l : ℝ}

/-- The vanishing of the speed at the lower endpoint follows from the
radial limit theorem and the vanishing of the profile. -/
theorem maximal_decay (h : Radial m p (S K) f U Y) (hK : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hl : 0 ≤ l)
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hmax : IsGreatest (admissible m p f K) (U 0)) : Tendsto Y atTop (𝓝 0) := by
  obtain ⟨α,_,ht,_⟩ := proposition_4_10_positive_source h hK hl hf hlim hle
    (fun V Z hV => hmax.2 ⟨V,Z,by rw [weight_hyperbolic hK]; exact hV,rfl⟩)
  have he := ht.mul (tendsto_zero h hK)
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  rw [abs_deriv_eq h ht',div_mul_cancel₀ _ (h.pos _ ht'.le).ne']

/-- Only the source on positive heights affects the radial branches. -/
theorem compare_profiles (h : Radial m p (S K) f U Y)
    (g : Radial m p (S k) f V Z) (hK : 0 < K) (hk : K < k)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hl : 0 ≤ l)
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hmax : IsGreatest (admissible m p f K) (U 0))
    (hmax' : IsGreatest (admissible m p f k) (V 0)) (hfast : Fast m p k f) :
    U 0 < V 0 ∧ ∀ r ≥ 0, ∀ t ≥ 0, U r = V t → Y r < Z t := by
  obtain ⟨q,hc,hm,he,_⟩ := positive_extension h.fpos h.fmono h.fc
  have hq : ContinuousOn q (Ioi 0) := hc.mono Ioi_subset_Ici_self
  have h₁ := ((to_branch h).change_source hq he).entire h.pos
  have h₂ := ((to_branch g).change_source hq he).entire g.pos
  have h₃ : IsGreatest (admissible m p q k) (V 0) := by
    rw [admissible_congr he]
    exact hmax'
  refine limit_profiles h₁ h₂ hK hk hc hm (sourceLip_congr he (sourceLip_of_c2 hf))
    (maximal_decay h hK hf hl hlim hle hmax) h₃ ?_
  intro a ha M
  obtain ⟨B,hB⟩ := hfast _ ha M
  exact ⟨B,fun A Z hA => hB A Z (hA.change_source h.fc (fun _ hx => (he _ hx).symm))⟩

end PLaplace.Phase.Slide
end
