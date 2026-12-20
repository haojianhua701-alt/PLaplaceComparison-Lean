module

public import PoleVariation
public import InteriorToZero
public import WronskianModel
public import SlopeCompletion

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Filter Topology Flux Existence Hyperbolic

variable {m : ℕ} {p b : ℝ}

/-- Every finite first zero moves strictly inward under an increase
in central height. The variation is constructed from the initial data
before applying the Wronskian comparison. -/
theorem first_zero_decreases (d : Problem m p) (hk : 0 < d.k)
    (hf : ContDiffOn ℝ 2 d.f (Ioi 0)) (he : ∀ s > 0, 0 < elasticity d.f p s)
    (hem : AntitoneOn (elasticity d.f p) (Ioi 0)) (hb : b ∈ crossingHeights d) :
    ∃ v < 0, HasDerivAt (firstZero d) v b := by
  have hl := sourceLip_of_c2 hf
  obtain ⟨hr,hz,hu⟩ := hits_of_crossing d hb
  have hi (T : ℝ) (ht : T ∈ Ioo 0 (firstZero d b)) : InteriorVariation d b T :=
    pole_variation d hl hf hb.1 ht.1 (fun _ hx => hu _ ⟨hx.1,hx.2.trans_lt ht.2⟩)
  obtain ⟨φ,P,hφ,hP,cφ,cP,hd,h₁,h₂⟩ := join_variations d hl hk hb hi
  have hbr : InitialBranch m p (S d.k) d.f (changeHeight d b).U (changeHeight d b).Y := by
    rw [← weight_hyperbolic hk]
    exact (changeHeight d b).branch
  rw [weight_hyperbolic hk] at h₁ h₂
  have hn := Wronskian.model_endpoint_neg hbr hk hr hz hu hf he hem cφ cP hφ hP h₁ h₂
  exact ⟨_,div_neg_of_neg_of_pos hn (firstZero_speed_pos d hb),firstZero_hasDerivAt d hl hb hd⟩

end PLaplace.Phase.Slide

namespace PLaplace.Manuscript
open PLaplace.Phase PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K l : ℝ} {f : ℝ → ℝ}

/-- Lemma 5.2. Both the interval of entire initial heights and the
range of speeds at every positive height follow from the source data. -/
theorem lemma_5_2 (hm : 0 < m) (hp : 1 < p) (hK : 0 < K)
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
      (m:ℝ)+1 < p) 
    (he : ∀ s > 0, 0 < elasticity f p s)
    (hem : AntitoneOn (elasticity f p) (Ioi 0)) :
    let b := sSup (admissible m p f K)
    IsGreatest (admissible m p f K) b ∧ admissible m p f K = Ioc 0 b ∧
      ∀ V Z, Radial m p (S K) f V Z → V 0 = b →
        ∀ s ∈ Ioc 0 b, slopes m p K f s = Icc 0 (Slide.speed V Z s) := by
  have hmax := (lemma_4_2 hm hp hK hf hpos hfm hlim hle hO ht hg K le_rfl).2.1
  obtain ⟨d,hk,heq,hf',he',hem'⟩ := extend_source hm hp hK hf hpos hfm he hem
  have hi : admissible m p f K = Ioc 0 (sSup (admissible m p f K)) := by
    have hne : (admissible m p d.f d.k).Nonempty := by rw [heq]; exact ⟨_,hmax.1⟩
    have hbd : BddAbove (admissible m p d.f d.k) := by rw [heq]; exact ⟨_,hmax.2⟩
    rw [← heq]
    exact admissible_interval_of_negative d (sourceLip_of_c2 hf')
      (fun _ hb => first_zero_decreases d (hK.trans_eq hk.symm) hf' he' hem' hb) hne hbd
  refine ⟨hmax,hi,?_⟩
  intro V Z g hb s hs
  exact Subset.antisymm
    ((slopes_bounds hm hp hK hf hpos hfm hlim hle hO ht hg).1 V Z g hb _ hs.1 hs.2)
    (realized_lower hm hp hK hf hpos hfm hi g hb hs)

end PLaplace.Manuscript
end
