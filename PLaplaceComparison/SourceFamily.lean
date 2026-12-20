module

public import PLaplaceComparison.NormalizedControl
public import PLaplaceComparison.CompactSource

@[expose] public section


/-! Compactness of the normalized nonlinearities in Lemma 3.5. -/
namespace PLaplace.Existence
open Set Filter Topology

structure TailControl (f : ℝ → ℝ) (σ L : ℝ) : Prop where
  hz : 0 ≤ σ
  hL : 0 ≤ L
  hc : ContinuousOn f (Ici 0)
  hp : ∀ s > 0, 0 < f s
  hm : MonotoneOn f (Ici 0)
  hl : SourceLip f
  scale : ∀ x > σ, ∀ y ≥ x, f y / f x ≤ (y/x)^L

namespace TailControl
variable {f : ℝ → ℝ} {σ L : ℝ} {b : ℕ → ℝ}
    (h : TailControl f σ L) (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop)
include h hb ht

theorem eventual_bound (x : ℝ) (_hx : 0 < x) :
    ∃ B ≥ 0, ∀ᶠ n in atTop, normalized f (b n) x ≤ B := by
  have hy : 0 < max x 1 := zero_lt_one.trans_le (le_max_right x _)
  refine ⟨(max x 1)^L, (Real.rpow_pos_of_pos hy _).le,?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop σ)] with n hn
  have hmon := normalized_mono (hb n) (h.hp _ (hb n)) h.hm
  refine (hmon _hx.le hy.le (le_max_left x 1)).trans ?_
  unfold normalized
  simpa only [mul_div_cancel_left₀ _ (hb n).ne'] using
    h.scale (b n) hn (b n * max x 1) (le_mul_of_one_le_right (hb n).le (le_max_right x 1))

theorem local_lip (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) :
    ∃ M ≥ 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a c, ∀ y ∈ Icc a c,
      |normalized f (b n) x - normalized f (b n) y| ≤ M*|x-y| := by
  obtain ⟨B,hB,hbound⟩ := h.eventual_bound hb ht c (ha.trans_le hac)
  refine ⟨B*(L/a),mul_nonneg hB (div_nonneg h.hL ha.le),?_⟩
  filter_upwards [hbound,ht.eventually (eventually_gt_atTop (σ/a))] with n hn hcut
  have hmon := normalized_mono (hb n) (h.hp _ (hb n)) h.hm
  have hpos := normalized_pos (hb n) h.hp
  have h1 (x : ℝ) (hx : x ∈ Icc a c) (y : ℝ) (hy : y ∈ Icc a c) (hxy : x ≤ y) :
      |normalized f (b n) y-normalized f (b n) x| ≤ B*(L/a)*|y-x| := by
    have hxp := ha.trans_le hx.1
    have hyp := ha.trans_le hy.1
    rw [abs_of_nonneg (sub_nonneg.mpr (hmon hxp.le hyp.le hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hs := ((div_lt_iff₀ ha).mp hcut).trans_le (mul_le_mul_of_nonneg_left hx.1 (hb n).le)
    exact ratio_lip_aux h.hL ha hx.1 hxy (hpos y hyp)
      ((hmon hyp.le (ha.trans_le hac).le hy.2).trans hn) (hpos x hxp)
      (normalized_dilation (hb n) h.hp h.scale hs hxp hxy)
  intro x hx y hy
  rcases le_total x y with hxy|hyx
  · rw [abs_sub_comm,abs_sub_comm x]
    exact h1 x hx y hy hxy
  exact h1 y hy x hx hyx

theorem extract :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧
      MonotoneOn g (Ici 0) ∧ SourceLip g ∧ (∀ x > 0, 0 < g x) ∧
      ∀ x > 0, Tendsto (fun n => normalized f (b (φ n)) x) atTop (𝓝 (g x)) := by
  have hmon (n : ℕ) := normalized_mono (hb n) (h.hp _ (hb n)) h.hm
  have hn (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ normalized f (b n) x := by
    rcases hx.eq_or_lt with he|he
    · subst x
      have h0 : 0 ≤ f 0 := ge_of_tendsto
        ((h.hc 0 le_rfl).mono Ioi_subset_Ici_self)
        (eventually_mem_nhdsWithin.mono (fun y hy => (h.hp y hy).le))
      simp only [normalized,mul_zero]
      exact div_nonneg h0 (h.hp _ (hb n)).le
    exact (normalized_pos (hb n) h.hp _ he).le
  obtain ⟨φ,hφ,g,hc,hm,hl,hlim⟩ := compact_source (fun n => normalized f (b n)) hmon hn
    (fun x hx => by obtain ⟨B,_,he⟩ := h.eventual_bound hb ht x hx; exact ⟨B,he⟩)
    (h.local_lip hb ht)
  refine ⟨φ,hφ,g,hc,hm,hl,?_,hlim⟩
  have hg : g 1 = 1 := tendsto_nhds_unique (hlim 1 zero_lt_one)
    (by simp only [normalized,mul_one,div_self (h.hp _ (hb _)).ne']; exact tendsto_const_nhds)
  intro x hx
  rcases le_total 1 x with hy|hy
  · exact (show 0 < g 1 by rw [hg]; exact zero_lt_one).trans_le
      (hm (show (0:ℝ) ≤ 1 from zero_le_one) hx.le hy)
  have hp := Real.rpow_pos_of_pos (one_div_pos.mpr hx) L
  refine (one_div_pos.mpr hp).trans_le (ge_of_tendsto (hlim x hx) ?_)
  filter_upwards [(ht.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop (σ/x))] with n hn
  have hs := (div_lt_iff₀ hx).mp hn
  have he := normalized_dilation (hb (φ n)) h.hp h.scale hs hx hy
  rw [show normalized f (b (φ n)) 1 = 1 by
    simp [normalized, (h.hp _ (hb (φ n))).ne']] at he
  exact (div_le_iff₀ hp).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ (normalized_pos (hb (φ n)) h.hp x hx)).mp he)

end TailControl
end PLaplace.Existence
