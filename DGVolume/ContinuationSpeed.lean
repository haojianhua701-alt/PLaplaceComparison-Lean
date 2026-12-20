module

public import HeightInterval
public import GapContact

@[expose] public section

noncomputable section
namespace PLaplace.Continuation
open Set Function Filter Topology PLaplace.Existence PLaplace.Phase.Slide

variable {m : ℕ} {p b s a R : ℝ} {d : Problem m p} {D : ℕ → Problem m p}

/-- The speed at level s, using the constructed profile and its first zero. -/
def atLevel (d : Problem m p) (b s : ℝ) :=
  (changeHeight d b).speedAt (firstZero d b) s

theorem speed_positive (h : hits d R) (hs : s ∈ Ico 0 d.b) :
    0 < d.speedAt R s := by
  rw [← d.initial] at hs
  obtain ⟨ht,_,hp,_⟩ := h.inverse_data (Ico_subset_Icc_self hs)
  exact d.branch.positive_speed d.data.hc d.data.hs (hp hs.2)
    (fun t hx => h.2.2 t ⟨hx.1,hx.2.trans_le ht.2⟩)

theorem atLevel_positive (hb : b ∈ crossingHeights d) (hs : s ∈ Ico 0 b) :
    0 < atLevel d b s :=
  speed_positive (hits_of_crossing d hb) (by rw [value_at hb.1]; exact hs)

/-- Both source and central height may move. The target height may be zero. -/
theorem moving_level (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hb : b ∈ crossingHeights d) {x z : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 b))
    (hs : s ∈ Ico 0 b) (hz : Tendsto z atTop (𝓝 s))
    (hn : ∀ᶠ j in atTop, 0 ≤ z j) :
    Tendsto (fun j => atLevel (D j) (x j) (z j)) atTop (𝓝 (atLevel d b s)) := by
  let Q := fun j => changeHeight (D j) (x j)
  have hp : 0 < b := hb.1
  have hc : Problem.Converges Q (changeHeight d b) := by
    refine ⟨hd.k,?_,hd.f⟩
    rw [value_at hp]
    apply hx.congr'
    filter_upwards [hx.eventually (lt_mem_nhds hp)] with j hj
    exact (value_at (d := D j) hj).symm
  obtain ⟨hr,he,hp'⟩ := hits_of_crossing d hb
  obtain ⟨ρ,hρ,heρ⟩ := hc.crossing hl hr he hp'
  have hi : ∀ᶠ j in atTop, z j ∈ Icc 0 (Q j).b := by
    filter_upwards [hn,hz.eventually_lt hc.b (by rw [value_at hp]; exact hs.2)] with j hj hl'
    exact ⟨hj,hl'.le⟩
  have ht := hc.speed_at_height hl hr he hp' hρ heρ
    (by rw [value_at hp]; exact Ico_subset_Icc_self hs) hi hz
  apply ht.congr'
  filter_upwards [heρ] with j hj
  have heq : firstZero (D j) (x j) = ρ j := hits.eq (d := Q j) hj
  unfold atLevel
  rw [heq]

theorem level_continuous (hl : SourceLip d.f) :
    ContinuousOn (fun z : ℝ × ℝ => atLevel d z.1 z.2)
      {z | z.1 ∈ crossingHeights d ∧ z.2 ∈ Ico 0 z.1} := by
  intro z hz
  apply tendsto_iff_seq_tendsto.mpr
  intro y hy
  obtain ⟨ht,hi⟩ := tendsto_nhdsWithin_iff.mp hy
  have hd : Problem.Converges (fun _ => d) d :=
    ⟨tendsto_const_nhds,tendsto_const_nhds,fun _ _ => tendsto_const_nhds⟩
  exact moving_level hd hl hz.1 ht.fst_nhds hz.2 ht.snd_nhds (hi.mono fun _ h => h.2.1)

theorem uniform_level (hd : Problem.Converges D d) (hl : SourceLip d.f)
    (hb : b ∈ crossingHeights d) (ha : a < b) :
    TendstoUniformlyOn (fun j => atLevel (D j) b) (atLevel d b) atTop (Icc 0 a) := by
  have hc := hits_of_crossing d hb
  have hac : a < (changeHeight d b).b := by rwa [value_at hb.1]
  apply uniform_of_moving
    ((Problem.speedAt_continuous hc.1 hc.2.1 hc.2.2).mono (Icc_subset_Icc_right hac.le))
  intro φ hφ s hs z hzi hzl
  exact moving_level (hd.subseq hφ) hl hb tendsto_const_nhds
    ⟨hs.1,hs.2.trans_lt ha⟩ hzl (Eventually.of_forall fun j => (hzi j).1)

end PLaplace.Continuation
end
