module

public import LocalRadius

/-!
# Large initial heights above the dimension

The positive geometric part of the derivative of `S Y` controls the
drop in height. If a high branch survives to radius two, the estimate
at radius one already rules it out. Thus a fixed compact radial interval
suffices for the lower bound on the speed, including at the first zero.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Phase.Slide
open Set Filter Topology PLaplace.Flux

variable {m : ℕ} {p K : ℝ} {f U Y : ℝ → ℝ}

theorem super_drop (h : InitialBranch m p (S K) f U Y)
    (hk : 0 < K) (hp : (m:ℝ)+1 < p) {r : ℝ} (hr : 0 < r)
    (hu : ∀ t ∈ Ico 0 r, 0 < U t) :
    U 0 - U r ≤ (p-1)/(p-1-(m:ℝ)) * (S K r * Y r) := by
  have hp' := sub_pos.mpr h.hp
  have hgap : 0 < p-1-(m:ℝ) := by linarith only [hp]
  have hc := div_pos hp' hgap
  have he : (p-1)/(p-1-(m:ℝ)) * (1 - (m:ℝ)/(p-1)) = 1 := by
    field_simp
  apply drop_of_derivative h hk hr hu
  intro t ht
  have hy := speed_pos h hk ht.1 (fun _ hx => hu _ ⟨hx.1,hx.2.trans ht.2⟩)
  have hforce := div_pos (mul_pos (s_pos hk ht.1) (h.fpos _ (hu t ⟨ht.1.le,ht.2⟩)))
    (mul_pos hp' (Real.rpow_pos_of_pos hy (p-2)))
  calc
    Y t ≤ C K t * Y t := le_mul_of_one_le_left hy.le (Real.one_le_cosh _)
    _ = (p-1)/(p-1-(m:ℝ)) * ((1 - (m:ℝ)/(p-1)) * C K t * Y t) := by
      rw [← mul_assoc, ← mul_assoc, he, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hforce.le) hc.le

/-- As the initial height tends to infinity, the speed tends to infinity
uniformly over every fixed lower range of heights on first-zero branches. -/
theorem super_fast (hk : 0 < K) (hp : (m:ℝ)+1 < p)
    (hH : Tendsto (Scale.H f p) atTop atTop) (a M : ℝ) :
    ∃ B : ℝ, ∀ U Y, InitialBranch m p (S K) f U Y → B ≤ U 0 →
      ∀ R > 0, U R = 0 → (∀ t ∈ Ico 0 R, 0 < U t) →
        ∀ t ∈ Icc 0 R, U t ≤ a → M < Y t := by
  have hp' : 1 < p := by linarith only [hp, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨D,_,hd⟩ := bound_radius (m := m) hp' hk hH zero_lt_one
  let c := (p-1) / (p-1-(m:ℝ))
  have hc : 0 < c := div_pos (sub_pos.mpr hp') (by linarith only [hp])
  let A := a + c * (S K 2 * max M 0)
  refine ⟨max (D + c*D) A + 1, ?_⟩
  intro U Y h hB R _ _ hu t ht hta
  have hbig : D + c*D < U 0 :=
    (le_max_left _ A).trans_lt ((lt_add_one _).trans_le hB)
  have hlarge : A < U 0 :=
    (le_max_right _ _).trans_lt ((lt_add_one _).trans_le hB)
  have hR : R ≤ 2 := by
    by_contra! hR
    have hu' : ∀ x ∈ Icc 0 (2*(1:ℝ)), 0 < U x := by
      rw [mul_one]
      exact fun x hx => hu x ⟨hx.1,hx.2.trans_lt hR⟩
    obtain ⟨h1,h2⟩ := hd h hu'
    have h3 := (super_drop h hk hp zero_lt_one (fun x hx =>
      hu x ⟨hx.1,hx.2.trans (one_lt_two.trans hR)⟩)).trans (mul_le_mul_of_nonneg_left h2 hc.le)
    linarith only [h1,h3,hbig]
  have hs := s_pos hk (show (0:ℝ) < 2 by norm_num)
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (by
    intro he
    rw [← he] at hta
    exact (not_le.mpr hlarge) (hta.trans (le_add_of_nonneg_right
      (mul_nonneg hc.le (mul_nonneg hs.le (le_max_right M 0))))))
  have hdrop := super_drop h hk hp ht'
    (fun x hx => hu x ⟨hx.1,hx.2.trans_le ht.2⟩)
  by_contra! hle
  have hsy := mul_le_mul (area_mono hk (ht.2.trans hR)) (hle.trans (le_max_left M 0))
    (h.nonneg t ht.1) hs.le
  have he := hdrop.trans (mul_le_mul_of_nonneg_left hsy hc.le)
  unfold A at hlarge
  linarith only [hlarge, he, hta]

end PLaplace.Phase.Slide
end
