module

public import CompareProfiles
public import PowerTail
public import PowerRescale
public import CriticalFast
public import SuperFast

@[expose] public section

noncomputable section
namespace PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

variable {l d : ℝ}

/-- Strict curvature comparison for the maximal positive profiles.
The comparison is obtained by continuing the phase separation of finite
branches and then excluding a common pole and any interior contact. -/
theorem corollary_4_2 (hm : 0 < m) (hp : 1 < p) (hK : 0 < K) (hk : K < k)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0))
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l)) (hl : 0 ≤ l)
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hg : (∃ σ L : ℝ, 0 ≤ σ ∧ (∀ s > σ, s * deriv f s ≤ L * f s) ∧
        (p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)) ∨
      (p = (m:ℝ)+1 ∧ ∃ α > 0, Tendsto (fun s => deriv f s / f s) atTop (𝓝 α)) ∨
      (m:ℝ)+1 < p) :
    let b := sSup (admissible m p f K)
    let c := sSup (admissible m p f k)
    IsGreatest (admissible m p f K) b ∧ IsGreatest (admissible m p f k) c ∧ b < c ∧
    ∀ U Y V Z, Radial m p (S K) f U Y → U 0 = b →
      Radial m p (S k) f V Z → V 0 = c →
      ∀ r ≥ 0, ∀ t ≥ 0, U r = V t → Y r < Z t := by
  have hM := lemma_4_2 hm hp hK hf hpos hfm hlim hle hO ht hg
  have h₁ := (hM K le_rfl).2.1
  have h₂ := (hM k hk.le).2.1
  have hk' := hK.trans hk
  have hfast : Fast m p k f := by
    rcases hg with h|⟨he,α,ha,hg'⟩|h
    · exact fast_polynomial hm hp hk' hf hpos hfm ht h
    · exact fun a _ M => critical_fast hm hk' he ht ha hg' hf hpos a M
    exact fun a _ M => super_fast hk' h ht a M
  refine ⟨h₁,h₂,?_,?_⟩
  · obtain ⟨A,B,hA,hb⟩ := h₁.1
    obtain ⟨C,D,hC,hc⟩ := h₂.1
    rw [weight_hyperbolic hK] at hA
    rw [weight_hyperbolic hk'] at hC
    have h₁' : IsGreatest (admissible m p f K) (A 0) := hb.symm ▸ h₁
    have h₂' : IsGreatest (admissible m p f k) (C 0) := hc.symm ▸ h₂
    exact hb.symm.trans_lt (((compare_profiles hA hC hK hk hf hl hlim hle
      h₁' h₂' hfast).1).trans_eq hc)
  intro A B C D hA hb hC hc
  exact (compare_profiles hA hC hK hk hf hl hlim hle
    (hb.symm ▸ h₁) (hc.symm ▸ h₂) hfast).2

/-- The power law conclusion, including existence of the maximal height.
No phase monotonicity or comparison of different curvatures is assumed. -/
theorem corollary_4_2_power (hm : 0 < m) (hp : 1 < p) (hK : 0 < K) (hd : 0 < d)
    (hsub : p < (m:ℝ)+1 → d < ((m:ℝ)+1)*p/((m:ℝ)+1-p)-p) :
    let f : ℝ → ℝ := fun s => s^(p-1+d)
    let b := sSup (admissible m p f K)
    IsGreatest (admissible m p f K) b ∧
      ∀ U Y, Radial m p (S K) f U Y → U 0 = b →
        StrictMonoOn (fun t => Y t / U t ^ (1+d/p)) (Ici 0) := by
  let f : ℝ → ℝ := fun s => s^(p-1+d)
  have hp' : 0 < p := by linarith
  obtain ⟨hc,hp₀,hmon,hlim,ht⟩ := power_data hp hd
  have htail := power_tail hp hd hsub
  have hthreshold : 0 < ((m:ℝ)*K/p)^p :=
    Real.rpow_pos_of_pos (div_pos (mul_pos (Nat.cast_pos.mpr hm) hK) hp') _
  have hmax := (lemma_4_2 hm hp hK hc hp₀ hmon hlim hthreshold.le
    (fun he => (hthreshold.ne he).elim) ht (Or.inl htail) K le_rfl).2.1
  refine ⟨hmax,?_⟩
  intro A B hA h₀ r hr t ht' hrt
  have hg : IsGreatest (admissible m p f K) (A 0) := h₀.symm ▸ hmax
  obtain ⟨_,hk,hC,hg',hu,he,hW⟩ := power_scaled_pair hA hK hd hg hr hrt
  have ha := fast_polynomial hm hp (hK.trans hk) hc hp₀ hmon ht htail
  have hs := (compare_profiles hA hC hK hk hc le_rfl hlim hthreshold.le hg hg' ha).2 r hr _ hu he
  apply (power_speed_ratio_iff (hA.pos r hr) (hA.pos t ht') d p).mpr
  exact hs.trans_eq hW

end PLaplace.Manuscript
end
