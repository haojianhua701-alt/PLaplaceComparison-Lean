module

public import RangedRadius

/-!
# Large initial heights above the dimension

The positive geometric part of the derivative of `S Y` controls the
drop in height. If a high branch survives to radius two, the estimate
at radius one already rules it out. Thus a fixed compact radial interval
suffices for the lower bound on the speed, including at the first zero.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Ranged
open Set Filter Topology PLaplace.Flux PLaplace.Existence

variable {m : ℕ} {p k K : ℝ} {f U Y : ℝ → ℝ}

theorem super_drop (h : InitialBranch m p (weight k) f U Y)
    (hk : 0 ≤ k) (hp : (m:ℝ)+1 < p) {r : ℝ} (hr : 0 < r)
    (hu : ∀ t ∈ Ico 0 r, 0 < U t) :
    U 0 - U r ≤ (p-1)/(p-1-(m:ℝ)) * (weight k r * Y r) := by
  have hp' := sub_pos.mpr h.hp
  have hgap : 0 < p-1-(m:ℝ) := by linarith only [hp]
  have hc := div_pos hp' hgap
  have he : (p-1)/(p-1-(m:ℝ)) * (1 - (m:ℝ)/(p-1)) = 1 := by
    field_simp
  apply drop_of_derivative h hk hr hu
  intro t ht
  have hy := speed_pos h hk ht.1 (fun _ hx => hu _ ⟨hx.1,hx.2.trans ht.2⟩)
  have hforce := div_pos (mul_pos (w_pos hk ht.1) (h.fpos _ (hu t ⟨ht.1.le,ht.2⟩)))
    (mul_pos hp' (Real.rpow_pos_of_pos hy (p-2)))
  calc
    Y t ≤ C k t * Y t := le_mul_of_one_le_left hy.le (Real.one_le_cosh _)
    _ = (p-1)/(p-1-(m:ℝ)) * ((1 - (m:ℝ)/(p-1)) * C k t * Y t) := by
      rw [← mul_assoc, ← mul_assoc, he, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hforce.le) hc.le

/-- The threshold applies uniformly for the full range of curvatures,
including zero. A branch starting above it has a finite first zero and
its speed stays above the prescribed value at all low heights. -/
theorem super_uniform (hk : 0 < K) (hp : (m:ℝ)+1 < p)
    (hH : Tendsto (Scale.H f p) atTop atTop) (a M : ℝ) :
    ∃ B : ℝ, ∀ k ∈ Icc 0 K, ∀ U Y, InitialBranch m p (weight k) f U Y → B ≤ U 0 →
      ∃ R > 0, U R = 0 ∧ (∀ t ∈ Ico 0 R, 0 < U t) ∧
        ∀ t ∈ Icc 0 R, U t ≤ a → M < Y t := by
  have hp' : 1 < p := by linarith only [hp, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨D,_,hd⟩ := bound_radius (m := m) hp' hk hH zero_lt_one
  let c := (p-1) / (p-1-(m:ℝ))
  have hc : 0 < c := div_pos (sub_pos.mpr hp') (by linarith only [hp])
  let A := a + c * (weight K 2 * max M 0)
  refine ⟨max (D + c*D) A + 1, ?_⟩
  intro k hkt U Y h hB
  have hbig : D + c*D < U 0 :=
    (le_max_left _ A).trans_lt ((lt_add_one _).trans_le hB)
  have hlarge : A < U 0 :=
    (le_max_right _ _).trans_lt ((lt_add_one _).trans_le hB)
  have hshort : ¬ ∀ x ∈ Icc 0 2, 0 < U x := by
    intro hu
    have hu' : ∀ x ∈ Icc 0 (2*(1:ℝ)), 0 < U x := by simpa only [mul_one] using hu
    obtain ⟨h1,h2⟩ := hd h hkt.1 hkt.2 hu'
    have h3 := (super_drop h hkt.1 hp zero_lt_one (fun x hx =>
      hu x ⟨hx.1,hx.2.le.trans one_le_two⟩)).trans (mul_le_mul_of_nonneg_left h2 hc.le)
    linarith only [h1,h3,hbig]
  rcases h.alternative (weight_cont k).continuousOn (weight_pos k hkt.1) with
    hall | ⟨R,hR,hR0,hu,_⟩
  · exact (hshort (fun x hx => hall.pos x hx.1)).elim
  refine ⟨R,hR,hR0,hu,?_⟩
  have hr : R ≤ 2 := le_of_not_gt fun he => hshort (fun x hx => hu x ⟨hx.1,hx.2.trans_lt he⟩)
  intro t ht hta
  have htwo : (0:ℝ) < 2 := by norm_num
  have hs := w_pos hk.le htwo
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (by
    intro he
    rw [← he] at hta
    exact (not_le.mpr hlarge) (hta.trans (le_add_of_nonneg_right
      (mul_nonneg hc.le (mul_nonneg hs.le (le_max_right M 0))))))
  have hdrop := super_drop h hkt.1 hp ht'
    (fun x hx => hu x ⟨hx.1,hx.2.trans_le ht.2⟩)
  by_contra! hle
  have hsy := mul_le_mul ((area_mono hkt.1 (ht.2.trans hr)).trans (w_le hkt.1 hkt.2 htwo.le)) (hle.trans (le_max_left M 0))
    (h.nonneg t ht.1) hs.le
  have he := hdrop.trans (mul_le_mul_of_nonneg_left hsy hc.le)
  unfold A at hlarge
  linarith only [hlarge, he, hta]

end PLaplace.Phase.Ranged
end
