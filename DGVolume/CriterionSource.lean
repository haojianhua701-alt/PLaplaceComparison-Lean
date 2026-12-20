module

public import PLaplaceCombined

@[expose] public section

/-!
# Source data at the origin in the integral criterion

Changing the value at zero leaves the original interval integral unchanged.
The continuous extension supplies the initial data for the radial equation.
-/

namespace PLaplace.Euclidean

open Set Existence

theorem criterion_source {f : ℝ → ℝ} {q : ℝ} (hc : ContDiffOn ℝ 2 f (Ioi 0))
    (hf : ∀ s > 0, 0 < f s) (hm : MonotoneOn f (Ioi 0))
    (hg : ∀ s > 0, s * f s ≤ q * (∫ t in (0:ℝ)..s, f t)) :
    ∃ g : ℝ → ℝ, EqOn f g (Ioi 0) ∧ ContinuousOn g (Ici 0) ∧ MonotoneOn g (Ici 0) ∧
      SourceLip g ∧ Scale.Primitive (fun s => ∫ t in (0:ℝ)..s, f t) g q := by
  obtain ⟨g,hgc,hgm,he,hint⟩ := positive_extension hf hm hc.continuousOn
  have heq : EqOn (fun s => ∫ t in (0:ℝ)..s, f t) (fun s => ∫ t in (0:ℝ)..s, g t) (Ici 0) := by
    intro s hs
    rcases (show 0 ≤ s from hs).eq_or_lt with h | h
    · subst s
      simp
    exact (hint s h).symm
  obtain ⟨hcont,hder⟩ := integral_from_zero hgc
  refine ⟨g, fun s hs => (he s hs).symm, hgc, hgm,
    sourceLip_congr he (Hyperbolic.sourceLip_of_c2 hc), ?_⟩
  refine ⟨by simp, hcont.congr heq, ?_, ?_, hgm.mono Ioi_subset_Ici_self, ?_⟩
  · intro s hs
    exact (hder s hs).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (Ici_mem_nhds hs))
  · intro s hs
    rw [he s hs]
    exact hf s hs
  · intro s hs
    rw [he s hs]
    exact hg s hs

theorem power_sourceLip (q : ℝ) : SourceLip (fun s : ℝ => s ^ q) := by
  apply Hyperbolic.sourceLip_of_c2
  exact contDiffOn_id.rpow_const_of_ne (fun s hs => (show 0 < s from hs).ne')

end PLaplace.Euclidean
