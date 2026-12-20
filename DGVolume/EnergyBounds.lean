module

public import PLaplaceApplications

@[expose] public section

/-! Estimates in height and energy, valid even across the first zero. -/
noncomputable section
namespace PLaplace.Phase.Variation
open Set

variable {δ p D M : ℝ}

theorem lower_power (hp : 1 < p) (hδ : 0 < δ)
    {y z : ℝ} (hy : δ ≤ y) (hz : δ ≤ z) :
    p * δ ^ (p-1) * |y-z| ≤ |y^p-z^p| := by
  suffices h : ∀ a b : ℝ, δ ≤ a → a ≤ b →
      p * δ ^ (p-1) * |b-a| ≤ |b^p-a^p| by
    rcases le_total y z with he|he
    · rw [abs_sub_comm y,abs_sub_comm (y^p)]
      exact h _ _ hy he
    exact h _ _ hz he
  intro a b ha hab
  rcases hab.eq_or_lt with he|he
  · simp [he]
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^p)
    (fun t => p * t^(p-1)) he
    (fun _ _ => (Real.hasDerivAt_rpow_const (Or.inr hp.le)).continuousAt.continuousWithinAt)
    (fun _ _ => Real.hasDerivAt_rpow_const (Or.inr hp.le))
  rw [eq_div_iff (sub_pos.mpr he).ne'] at hd
  rw [abs_of_pos (sub_pos.mpr he)]
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hδ.le (ha.trans ht.1.le) (sub_nonneg.mpr hp.le))
    (zero_lt_one.trans hp).le) (sub_nonneg.mpr hab)).trans_eq hd).trans (le_abs_self _)

theorem source_increment {J : ℝ → ℝ} {B : ℝ}
    (hJ : ∀ s, s ≤ B → ∃ v, |v| ≤ M ∧ HasDerivAt J v s)
    {u w : ℝ} (hu : u ≤ B) (hw : w ≤ B) :
    |J u - J w| ≤ M * |u-w| := by
  suffices h : ∀ a b : ℝ, a ≤ b → b ≤ B → |J b - J a| ≤ M * |b-a| by
    rcases le_total u w with he|he
    · rw [abs_sub_comm (J u),abs_sub_comm u]
      exact h _ _ he hw
    exact h _ _ he hu
  intro a b hab hb
  rcases hab.eq_or_lt with he|he
  · simp [he]
  have hj (s : ℝ) (hs : s ∈ Icc a b) := hJ s (hs.2.trans hb)
  choose! g hg using hj
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope J g he
    (fun s hs => (hg s hs).2.continuousAt.continuousWithinAt)
    (fun s hs => (hg s (Ioo_subset_Icc_self hs)).2)
  rw [eq_div_iff (sub_pos.mpr he).ne'] at hd
  rw [← hd,abs_mul]
  exact mul_le_mul_of_nonneg_right (hg _ (Ioo_subset_Icc_self ht)).1 (abs_nonneg _)

def factor (p δ D M : ℝ) :=
  max (p * δ ^ (p-1))⁻¹ D * (p/(p-1) * (1+M))

theorem factor_pos (hp : 1 < p) (_hδ : 0 < δ) (hD : 0 < D) (hM : 0 < M) :
    0 < factor p δ D M := by
  have hp' := zero_lt_one.trans hp
  have hn := sub_pos.mpr hp
  exact mul_pos (hD.trans_le (le_max_right _ _)) (mul_pos (div_pos hp' hn) (add_pos one_pos hM))

/-- The absolute change of velocity is controlled by the absolute
change of energy and height on any interval away from the pole. -/
theorem state_bound (hp : 1 < p) (hδ : 0 < δ) (hD : 0 < D) (hM : 0 < M)
    {u w y z a b k : ℝ} (hy : δ ≤ y) (hz : δ ≤ z)
    (hk : |k| ≤ D) (hJ : |a-b| ≤ M * |u-w|) :
    ‖(-y, -k * y^p) - (-z, -k * z^p)‖ ≤ factor p δ D M *
      ‖(u, (p-1)/p * y^p + a) - (w, (p-1)/p * z^p + b)‖ := by
  let X := ‖(u, (p-1)/p * y^p + a) - (w, (p-1)/p * z^p + b)‖
  let E := (p-1)/p * y^p + a - ((p-1)/p * z^p + b)
  have hu : |u-w| ≤ X := by
    simp only [X,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    exact le_max_left _ _
  have hE : |E| ≤ X := by
    simp only [X,E,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    exact le_max_right _ _
  have hp' := zero_lt_one.trans hp
  have hn := sub_pos.mpr hp
  have hpow : |y^p-z^p| ≤ p/(p-1) * (1+M) * X := by
    have h1 : y^p-z^p = p/(p-1) * (E - (a-b)) := by unfold E; field_simp; ring
    rw [h1,abs_mul,abs_of_pos (div_pos hp' hn),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (div_pos hp' hn).le
    rw [add_mul,one_mul]
    exact (abs_sub _ _).trans (add_le_add hE (hJ.trans (mul_le_mul_of_nonneg_left hu hM.le)))
  have hc : 0 < p * δ ^ (p-1) := mul_pos hp' (Real.rpow_pos_of_pos hδ _)
  change ‖(-y, -k * y^p) - (-z, -k * z^p)‖ ≤ _ * X
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  rw [neg_sub_neg,abs_sub_comm z,← mul_sub,abs_mul,abs_neg,factor,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow
    (le_max_of_le_right hD.le))
  apply max_le
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    rw [le_inv_mul_iff₀ hc]
    exact lower_power hp hδ hy hz
  exact mul_le_mul_of_nonneg_right (hk.trans (le_max_right _ _)) (abs_nonneg _)

end PLaplace.Phase.Variation
end
