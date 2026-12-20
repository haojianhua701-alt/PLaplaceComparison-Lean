module

public import HeightInterval

/-!
# Differentiating the first-zero radius

The canonical solution is defined by the clipped integral equation also
past its first zero. The mean value theorem therefore gives an exact
factorization on either side of a crossing height. Taking difference
quotients requires continuity of the moving speed only.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Filter Topology PLaplace.Existence

variable {m : ℕ} {p b r R v : ℝ}

/-- The derivative of the canonical extension, including beyond its
first zero, follows from the actual integral fixed point. -/
theorem canonical_deriv (d : Problem m p) (hr : 0 < r) :
    HasDerivAt d.U (-d.Y r) r := by
  have hd := height_deriv d.branch.cy d.b r
  rw [max_eq_left hr.le] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  exact d.fixed x hx.le

private theorem radius_mean (d : Problem m p) (hr : 0 < r) (hR : 0 < R)
    (hz : d.U r = 0) :
    ∃ t ∈ Icc (min R r) (max R r), d.U R = d.Y t * (r - R) := by
  rcases lt_trichotomy R r with h | h | h
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope d.U (fun x => -d.Y x) h
      (d.cont.mono (fun _ hx => hR.le.trans hx.1))
      (fun _ hx => canonical_deriv d (hR.trans hx.1))
    rw [hz,eq_div_iff (sub_pos.mpr h).ne'] at he
    rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨t,Ioo_subset_Icc_self ht,by linarith only [he]⟩
  · subst r
    exact ⟨R,by simp,by simp [hz]⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope d.U (fun x => -d.Y x) h
    (d.cont.mono (fun _ hx => hr.le.trans hx.1))
    (fun _ hx => canonical_deriv d (hr.trans hx.1))
  rw [hz,eq_div_iff (sub_pos.mpr h).ne'] at he
  rw [min_eq_right h.le,max_eq_left h.le]
  exact ⟨t,Ioo_subset_Icc_self ht,by linarith only [he]⟩

theorem firstZero_speed_pos (d : Problem m p) (hb : b ∈ crossingHeights d) :
    0 < (changeHeight d b).Y (firstZero d b) := by
  obtain ⟨hr,_,hp⟩ := hits_of_crossing d hb
  let q := changeHeight d b
  exact q.branch.positive_speed q.data.hc q.data.hs hr hp

/-- At the old zero, the new profile equals the displacement of its
zero times a factor converging to the strictly positive terminal speed. -/
theorem firstZero_factor (d : Problem m p) (hl : SourceLip d.f)
    (hb : b ∈ crossingHeights d) :
    ∃ A : ℝ → ℝ, Tendsto A (𝓝 b) (𝓝 ((changeHeight d b).Y (firstZero d b))) ∧
      ∀ᶠ x in 𝓝 b, (changeHeight d x).U (firstZero d b) =
        A x * (firstZero d x - firstZero d b) := by
  let R := firstZero d b
  obtain ⟨hR,_,hp⟩ := hits_of_crossing d hb
  let P := fun x t => t ∈ Icc (min R (firstZero d x)) (max R (firstZero d x)) ∧
    (changeHeight d x).U R = (changeHeight d x).Y t * (firstZero d x - R)
  let τ := fun x => Classical.epsilon (P x)
  have hτ : ∀ᶠ x in 𝓝 b, P x (τ x) := by
    filter_upwards [(crossingHeights_open d hl).mem_nhds hb] with x hx
    obtain ⟨hr,hz,_⟩ := hits_of_crossing d hx
    exact Classical.epsilon_spec (p := P x) (radius_mean (changeHeight d x) hr hR hz)
  have ht : Tendsto (firstZero d) (𝓝 b) (𝓝 R) := firstZero_continuousAt d hl hb
  have hmin : Tendsto (fun x => min R (firstZero d x)) (𝓝 b) (𝓝 R) := by
    simpa only [min_self] using (tendsto_const_nhds (x := R)).min ht
  have hmax : Tendsto (fun x => max R (firstZero d x)) (𝓝 b) (𝓝 R) := by
    simpa only [max_self] using (tendsto_const_nhds (x := R)).max ht
  have hlim : Tendsto τ (𝓝 b) (𝓝 R) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hmin hmax (hτ.mono fun _ h => h.1.1) (hτ.mono fun _ h => h.1.2)
  refine ⟨fun x => (changeHeight d x).Y (τ x),?_,hτ.mono (fun _ h => h.2)⟩
  apply tendsto_iff_seq_tendsto.mpr
  intro x hx
  have hu := hlim.comp hx
  exact (data_limit (d := d) hb.1 hx).moving hl hR hp (right_mem_Icc.mpr hR.le)
    (hu.eventually (Ici_mem_nhds hR)) hu

/-- Derivative of the first-zero time from the first variation evaluated
at the fixed terminal radius. -/
theorem firstZero_hasDerivAt (d : Problem m p) (hl : SourceLip d.f)
    (hb : b ∈ crossingHeights d)
    (hv : HasDerivAt (fun x => (changeHeight d x).U (firstZero d b)) v b) :
    HasDerivAt (firstZero d) (v / (changeHeight d b).Y (firstZero d b)) b := by
  obtain ⟨A,ht,he⟩ := firstZero_factor d hl hb
  have hy := firstZero_speed_pos d hb
  have hz := (hits_of_crossing d hb).2.1
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hq := (hasDerivAt_iff_tendsto_slope.mp hv).div
    (ht.mono_left nhdsWithin_le_nhds) hy.ne'
  apply hq.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds he,
    mem_nhdsWithin_of_mem_nhds (ht.eventually (lt_mem_nhds hy))] with x hx ha
  simp only [Pi.div_apply, slope_def_field, hz, hx, sub_zero]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ ha.ne']

/-- This implication leaves only the first-variation calculation and
its strict terminal sign to the linearized equation. -/
theorem admissible_interval_of_variation (d : Problem m p) (hl : SourceLip d.f)
    (hvar : ∀ b ∈ crossingHeights d, ∃ v < 0,
      HasDerivAt (fun x => (changeHeight d x).U (firstZero d b)) v b)
    (hne : (admissible m p d.f d.k).Nonempty) (hbd : BddAbove (admissible m p d.f d.k)) :
    admissible m p d.f d.k = Ioc 0 (sSup (admissible m p d.f d.k)) := by
  refine admissible_interval_of_negative d hl ?_ hne hbd
  intro b hb
  obtain ⟨v,hv,hd⟩ := hvar b hb
  exact ⟨_,div_neg_of_neg_of_pos hv (firstZero_speed_pos d hb),firstZero_hasDerivAt d hl hb hd⟩

end PLaplace.Phase.Slide
end
