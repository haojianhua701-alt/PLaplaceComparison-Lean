module

public import PLaplaceComparison.TrialOperator

@[expose] public section


/-!
# Varying source terms at positive heights

For a moving height converging to a positive value, monotonicity lets us
compare the source with its values at two fixed nearby heights. There is
no requirement that the values of the sources converge at zero.
-/

namespace PLaplace.Existence
open Set Filter Topology

theorem source_limit {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {x : ℕ → ℝ} {t : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hm : ∀ n, MonotoneOn (F n) (Ici 0))
    (hlim : ∀ t > 0, Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (ht : 0 < t) (hx : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun n => F n (x n)) atTop (𝓝 (f t)) := by
  have hc := (hf.continuousAt (Ici_mem_nhds ht)).tendsto
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hi : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
    have hj : ∀ᶠ s in 𝓝[<] t, a < f s :=
      (hc.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds ha)
    obtain ⟨s,hs,hs'⟩ := (hi.and hj).exists
    filter_upwards [hx.eventually (lt_mem_nhds hs.2),
      (hlim s hs.1).eventually (lt_mem_nhds hs')] with n hn hfn
    exact lt_of_lt_of_le hfn (hm n hs.1.le (hs.1.trans hn).le hn.le)
  intro a ha
  have hi : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
  have hj : ∀ᶠ s in 𝓝[>] t, f s < a :=
    (hc.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ha)
  obtain ⟨s,hs,hs'⟩ := (hi.and hj).exists
  have hpos := ht.trans hs
  filter_upwards [hx.eventually (gt_mem_nhds hs), hx.eventually (lt_mem_nhds ht),
    (hlim s hpos).eventually (gt_mem_nhds hs')] with n hn hn' hfn
  exact lt_of_le_of_lt (hm n hn'.le hpos.le hn.le) hfn

theorem clip_limit {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {b x : ℕ → ℝ} {a t : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hm : ∀ n, MonotoneOn (F n) (Ici 0))
    (hlim : ∀ t > 0, Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (ha : 0 < a) (hb : Tendsto b atTop (𝓝 a)) (ht : 0 < t)
    (hx : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun n => clip (b n) (F n) (x n)) atTop (𝓝 (clip a f t)) :=
  source_limit (F := F) (f := f) (x := fun n => min (max (x n) 0) (b n)) (t := min (max t 0) a)
    hf hm hlim (lt_min (ht.trans_le (le_max_left _ _)) ha)
    ((hx.max (tendsto_const_nhds (x := 0))).min hb)

end PLaplace.Existence
