module

public import PLaplaceComparison.Endpoint

@[expose] public section


/-!
# Extension of a source prescribed at strictly positive heights

At zero choose the infimum on the positive half-line. This continuous
extension preserves every radial primitive and each Lipschitz bound
on a closed interval of strictly positive heights.
-/

namespace PLaplace.Existence
open Set Filter Topology

theorem positive_extension {f : ℝ → ℝ} (hp : ∀ t > 0, 0 < f t)
    (hm : MonotoneOn f (Ioi 0)) (hc : ContinuousOn f (Ioi 0)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ MonotoneOn g (Ici 0) ∧
      (∀ t > 0, g t = f t) ∧ ∀ s > 0,
        (∫ x in (0:ℝ)..s, g x) = (∫ x in (0:ℝ)..s, f x) := by
  let A := f '' Ioi 0
  have hne : A.Nonempty := ⟨f 1,1,show (0:ℝ) < 1 from zero_lt_one,rfl⟩
  have hbb : BddBelow A := ⟨0,by
    rintro _ ⟨t,ht,rfl⟩
    exact (hp t ht).le⟩
  let g (t : ℝ) := if 0 < t then f t else sInf A
  have h0 : g 0 = sInf A := ite_eq_right (lt_irrefl _)
  have he (t : ℝ) (ht : 0 < t) : g t = f t := ite_eq_left ht
  have hmono : MonotoneOn g (Ici 0) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with e | hlt
    · rw [e]
    have hyt : 0 < y := (show 0 ≤ x from hx).trans_lt hlt
    rw [he y hyt]
    rcases (show 0 ≤ x from hx).eq_or_lt with ex | hxt
    · rw [← ex,h0]
      exact csInf_le hbb ⟨y,hyt,rfl⟩
    rw [he x hxt]
    exact hm hxt hyt hxy
  refine ⟨g,?_,hmono,he,?_⟩
  · intro x hx
    rcases (show 0 ≤ x from hx).eq_or_lt with ex | hxt
    · subst x
      apply tendsto_order.mpr
      constructor
      · intro a ha
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact ha.trans_le (hmono le_rfl hy hy)
      intro b hb
      rw [h0] at hb
      obtain ⟨_,⟨t,ht,rfl⟩,hbt⟩ := exists_lt_of_csInf_lt hne hb
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with y hy hyt
      rw [← he t ht] at hbt
      have ht' : 0 ≤ t := le_of_lt ht
      have hyt' : y ≤ t := le_of_lt hyt
      exact (hmono hy ht' hyt').trans_lt hbt
    have heg : g =ᶠ[𝓝 x] f := by
      filter_upwards [lt_mem_nhds hxt] with t ht
      exact he _ ht
    exact ((hc.continuousAt (Ioi_mem_nhds hxt)).congr_of_eventuallyEq heg).continuousWithinAt
  intro s hs
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  rw [uIoc_of_le hs.le] at hx
  exact he _ hx.1

theorem sourceLip_congr {f g : ℝ → ℝ} (he : ∀ t > 0, g t = f t)
    (hl : SourceLip f) : SourceLip g := by
  intro a b ha hab
  obtain ⟨C,hC,hf⟩ := hl a b ha hab
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  rw [he x (ha.trans_le hx.1), he y (ha.trans_le hy.1)]
  exact hf x hx y hy

end PLaplace.Existence
