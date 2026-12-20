module

public import RadialEnvelope
public import StrictCurvature
public import HeightSpeed

@[expose] public section

noncomputable section
namespace PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

variable {l d : ℝ}

/-- Comparison with the largest solution at the *same* curvature.
This proves the radial inequality without any interval hypothesis on
the admissible heights. In particular it does not use Lemma 5.2. -/
theorem radial_order (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0))
    (hlim : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hg : (∃ σ L : ℝ, 0 ≤ σ ∧ (∀ s > σ, s * deriv f s ≤ L * f s) ∧
        (p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ)) ∨
      (p = (m:ℝ)+1 ∧ ∃ α > 0, Tendsto (fun s => deriv f s / f s) atTop (𝓝 α)) ∨
      (m:ℝ)+1 < p) :
    let b := sSup (admissible m p f K)
    IsGreatest (admissible m p f K) b ∧
    ∀ V Z, Radial m p (S K) f V Z → V 0 = b →
      ∀ U Y, Radial m p (S K) f U Y →
        ∀ r ≥ 0, U r ≤ V 0 ∧ Y r ≤ Slide.speed V Z (U r) := by
  have hm' := lemma_4_2 hm hp hK hf hpos hfm hlim hle hO ht hg
  have hmax := (hm' K le_rfl).2.1
  refine ⟨hmax,?_⟩
  intro V Z g h0 U Y h r hr
  have hu : U r ≤ V 0 := by
    rw [h0]
    exact ((Hyperbolic.decreasing h hK).antitoneOn le_rfl hr hr).trans
      (hmax.2 ⟨U,Y,by rw [weight_hyperbolic hK]; exact h,rfl⟩)
  obtain ⟨ht',he'⟩ := radius_right ⟨h.pos _ hr,hu⟩ g.cu (tendsto_zero g hK)
  refine ⟨hu,?_⟩
  rw [Slide.speed,ite_eq_right (h.pos r hr).ne']
  obtain ⟨q,hc,hmq,he,_⟩ := positive_extension hpos hfm hf.continuousOn
  have hq := hc.mono Ioi_subset_Ici_self
  have h₁ := ((to_branch h).change_source hq he).entire h.pos
  have h₂ := ((to_branch g).change_source hq he).entire g.pos
  refine envelope h₁ h₂ hK hc hmq (sourceLip_congr he (sourceLip_of_c2 hf))
    ?_ ?_ ?_ _ hr _ ht' he'.symm
  · intro k hk
    rw [admissible_congr he]
    exact (hm' k hk.le).2.1
  · intro ε hε
    rw [h0]
    filter_upwards [(hm' K le_rfl).2.2 ε hε] with k hk
    rwa [admissible_congr he]
  intro k hk
  have hk' := hK.trans hk
  have hfast : Fast m p k f := by
    rcases hg with h|⟨he,α,ha,hg'⟩|h
    · exact fast_polynomial hm hp hk' hf hpos hfm ht h
    · exact fun a _ M => critical_fast hm hk' he ht ha hg' hf hpos a M
    exact fun a _ M => super_fast hk' h ht a M
  intro a ha M
  obtain ⟨B,hB⟩ := hfast _ ha M
  exact ⟨B,fun A Y hA => hB A Y
    (hA.change_source hf.continuousOn (fun _ hx => (he _ hx).symm))⟩

end PLaplace.Manuscript
end
