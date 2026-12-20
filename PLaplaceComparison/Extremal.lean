module

public import PLaplaceComparison.Shooting
public import PLaplaceComparison.MaxHeight

@[expose] public section


/-!
# The extremal height under the growth hypotheses of Lemma 3.5

The maximum and upper semicontinuity are obtained from the existence
and continuity of the constructed profiles. The two other growth regimes
of Lemma 4.2 require the large-height assertion of Proposition 3.11.
-/
namespace PLaplace
open Set Filter Topology Existence

theorem admissible_congr {m : ℕ} {p : ℝ} {f g : ℝ → ℝ} (he : ∀ x > 0, g x = f x) :
    admissible m p g = admissible m p f := by
  have hh {a b : ℝ → ℝ} (heq : ∀ x > 0, b x = a x) (k : ℝ) :
      admissible m p a k ⊆ admissible m p b k := by
    rintro t ⟨U,Y,h,rfl⟩
    refine ⟨U,Y,⟨h.hm,h.hp,h.pos,h.nonneg,h.pole,h.cu,h.cy,h.du,?_,?_,?_,?_⟩,rfl⟩
    · intro x hx
      rw [heq _ (h.pos _ hx.le)]
      exact h.flux _ hx
    · intro x hx
      rw [heq x hx]
      exact h.fpos x hx
    · intro x hx y hy hxy
      rw [heq _ hx,heq _ hy]
      exact h.fmono hx hy hxy
    exact h.fc.congr (fun _ hx => heq _ hx)
  funext k
  exact Subset.antisymm (hh (fun x hx => (he x hx).symm) k) (hh he k)

namespace Manuscript

theorem maximal_height_of_bound {m : ℕ} {p K l : ℝ} {f : ℝ → ℝ}
    (hm : 0 < m) (hp : 1 < p) (hk : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0))
    (hlim : Tendsto (fun s => f s / s^(p-1)) (𝓝[>] 0) (𝓝 l))
    (hle : l ≤ ((m:ℝ)*K/p)^p)
    (hO : l = ((m:ℝ)*K/p)^p → ∃ ε : ℝ, 0 < ε ∧
      (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε))
    (hbd : ∀ T ≥ K, ∃ B, ∀ k ∈ Icc K T, ∀ b ∈ admissible m p f k, b ≤ B) :
    ∀ k ≥ K, (∃ b > 0, Ioo 0 b ⊆ admissible m p f k) ∧
      IsGreatest (admissible m p f k) (sSup (admissible m p f k)) ∧
      ∀ ε > 0, ∀ᶠ t in 𝓝[Ici K] k, sSup (admissible m p f t) < sSup (admissible m p f k) + ε := by
  have hsmall (k : ℝ) (hk' : K ≤ k) : ∃ b > 0, Ioo 0 b ⊆ admissible m p f k := by
    have hp' := zero_lt_one.trans hp
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hK : 0 < (m:ℝ)*K/p := by positivity
    have hle' := hle.trans (Real.rpow_le_rpow hK.le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk' hm'.le) hp'.le) hp'.le)
    have ho (he : l = ((m:ℝ)*k/p)^p) :
        ∃ ε : ℝ, 0 < ε ∧ (fun s => f s / s^(p-1) - l) =O[𝓝[>] 0] (fun s => s^ε) := by
      apply hO
      exact le_antisymm hle ((Real.rpow_le_rpow hK.le
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk' hm'.le) hp'.le) hp'.le).trans he.ge)
    obtain ⟨b,hb,hi⟩ := Hyperbolic.small_height_interval hm hp (hk.trans_le hk')
      hf.continuousOn hpos hfm hlim hle' ho
    refine ⟨b,hb,?_⟩
    intro x hx
    obtain ⟨U,Y,hr,h0,_⟩ := hi x hx
    exact ⟨U,Y,by rw [weight_hyperbolic (hk.trans_le hk')]; exact hr,h0⟩
  obtain ⟨g,hg,hgm,he,_⟩ := positive_extension hpos hfm hf.continuousOn
  have hgp (x : ℝ) (hx : 0 < x) : 0 < g x := (he x hx).symm ▸ hpos _ hx
  have hm' := max_height hm hp hk hg hgp hgm (sourceLip_congr he (Hyperbolic.sourceLip_of_c2 hf))
  rw [admissible_congr he] at hm'
  have hne (k : ℝ) (hk' : K ≤ k) : (admissible m p f k).Nonempty := by
    obtain ⟨b,hb,hb'⟩ := hsmall k hk'
    exact (nonempty_Ioo.mpr hb).mono hb'
  exact fun k hk' => ⟨hsmall k hk',hm' hne hbd k hk'⟩

theorem growth_height_bound {m : ℕ} {p σ L K : ℝ} {f : ℝ → ℝ}
    (hm : 0 < m) (hp : 1 < p) (hk : 0 < K)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hfm : MonotoneOn f (Ioi 0))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hs : 0 ≤ σ) (hd : ∀ s > σ, s * deriv f s ≤ L * f s)
    (hsub : p < (m:ℝ)+1 → Subcritical f p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) σ) :
    ∀ T ≥ K, ∃ B, ∀ k ∈ Icc K T, ∀ b ∈ admissible m p f k, b ≤ B := by
  intro T _hT
  obtain ⟨B,_,hB⟩ := lemma_3_5 (K := T) hm hp hs hpos hfm (Or.inl ⟨hf,hd,ht⟩)
    hsub 1 zero_lt_one 1
  refine ⟨B,?_⟩
  rintro k hkt b ⟨U,Y,hU,h0⟩
  by_contra! hb
  have h : InitialBranch m p (weight k) f U Y :=
    ⟨hm,hp,hU.pos _ le_rfl,hU.nonneg,hU.pole,hU.cu,hU.cy,
      fun _ hr _ => hU.du _ hr,fun _ hr _ => hU.flux _ hr,hU.fpos,hU.fmono,hU.fc⟩
  obtain ⟨R,hR,hz,_⟩ := (hB b hb.le k ⟨hk.le.trans hkt.1,hkt.2⟩).2 U Y h h0
  exact (hU.pos _ hR.le).ne' hz

end Manuscript
end PLaplace
