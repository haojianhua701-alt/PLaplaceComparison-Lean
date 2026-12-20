module

public import RangedFast
public import RangedSuper

@[expose] public section

noncomputable section
namespace PLaplace.Manuscript
open Set Filter Topology Existence Phase

/-- Large initial heights in Proposition 3.11. Both the first zero and the
speed estimate concern the branch constructed from the prescribed data.
All constants here are uniform down to the flat parameter. -/
theorem proposition_3_11_radial {m : ℕ} {p K : ℝ} {f : ℝ → ℝ}
    (hm : 0 < m) (hp : 1 < p) (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (hmon : MonotoneOn f (Ioi 0))
    (ht : Tendsto (Scale.H f p) atTop atTop)
    (hdim : (m:ℝ)+1 ≤ p)
    (hcrit : p = (m:ℝ)+1 → ∃ α > 0, Tendsto (fun s => deriv f s / f s) atTop (𝓝 α))
    (a M : ℝ) :
    ∃ B > 0, ∀ b ≥ B, ∀ k ∈ Icc 0 K,
      (∃ U Y, InitialBranch m p (weight k) f U Y ∧ U 0 = b) ∧
      ∀ U Y, InitialBranch m p (weight k) f U Y → U 0 = b →
        ∃ R > 0, U R = 0 ∧ (∀ t ∈ Ico 0 R, 0 < U t) ∧
          ∀ t ∈ Icc 0 R, U t ≤ a → M < Y t := by
  have hk : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu : ∃ B : ℝ, ∀ k ∈ Icc 0 (max K 1), ∀ U Y,
      InitialBranch m p (weight k) f U Y → B ≤ U 0 →
      ∃ R > 0, U R = 0 ∧ (∀ t ∈ Ico 0 R, 0 < U t) ∧
        ∀ t ∈ Icc 0 R, U t ≤ a → M < Y t := by
    rcases hdim.eq_or_lt with he|hlt
    · obtain ⟨α,ha,hg⟩ := hcrit he.symm
      exact Ranged.critical_uniform hm hk he.symm ht ha hg hf hpos a M
    exact Ranged.super_uniform hk hlt ht a M
  obtain ⟨B,hB⟩ := hu
  obtain ⟨g,hgc,hgm,he,_⟩ := positive_extension hpos hmon hf.continuousOn
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro b hb k hkt
  have hbp := zero_lt_one.trans_le ((le_max_right _ _).trans hb)
  let d := Problem.ofData k b g hm hp hkt.1 hbp hgc
    (fun s hs => by rw [he s hs]; exact hpos s hs) hgm
  refine ⟨⟨d.U,d.Y,d.branch.change_source hf.continuousOn
    (fun s hs => (he s hs).symm),d.initial⟩,?_⟩
  intro U Y h h0
  exact hB k ⟨hkt.1,hkt.2.trans (le_max_left _ _)⟩ U Y h
    (((le_max_left _ _).trans hb).trans_eq h0.symm)

end PLaplace.Manuscript
end
