module

public import PLaplaceComparison.Euclidean
public import PLaplaceComparison.Scale

@[expose] public section


/-!
# Excluding an entire positive trajectory in Lemma 3.4

A critical power on the range of a single trajectory already conflicts
with the strict growth exponent. No information about f above U(0) is needed.
-/

namespace PLaplace.Scale

open Set

theorem critical_interval_excludes_growth {b p q : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hc : ∃ c > 0, ∀ s ∈ Ioc 0 b, f s = c * s ^ (q - 1)) :
    ¬ ∃ β A : ℝ, 0 < β ∧ β < q - p ∧ 1 ≤ A ∧
      ∀ s t : ℝ, 0 < s → s ≤ t → H f p t / H f p s ≤ A * (t / s) ^ β := by
  obtain ⟨c, hc, he⟩ := hc
  rintro ⟨β, A, _, hβ, hA, hg⟩
  let γ := q - p - β
  have hγ : 0 < γ := sub_pos.mpr hβ
  have hA' : 1 < A + 1 := lt_add_of_pos_left _ (zero_lt_one.trans_le hA)
  let t := (A + 1) ^ γ⁻¹
  have ht1 : 1 < t := Real.one_lt_rpow hA' (inv_pos.mpr hγ)
  have ht := zero_lt_one.trans ht1
  let s := b / t
  have hs : 0 < s := div_pos hb ht
  have hsb : s ≤ b := div_le_self hb.le ht1.le
  have hh : ∀ x ∈ Ioc (0 : ℝ) b, H f p x = c * x ^ (q-p) := by
    intro x hx
    unfold H
    rw [he x hx, mul_div_assoc, ← Real.rpow_sub hx.1, show q-1-(p-1) = q-p by ring]
  have h := hg s b hs hsb
  rw [hh b ⟨hb, le_rfl⟩, hh s ⟨hs, hsb⟩, mul_div_mul_left _ _ hc.ne',
      ← Real.div_rpow hb.le hs.le, show b / s = t by dsimp [s]; field_simp,
      show q-p = γ+β by dsimp [γ]; ring, Real.rpow_add ht] at h
  have hpow : t ^ γ = A + 1 := Real.rpow_inv_rpow (zero_lt_one.trans hA').le hγ.ne'
  rw [hpow] at h
  exact not_le_of_gt (mul_lt_mul_of_pos_right (lt_add_one A) (Real.rpow_pos_of_pos ht β)) h

end PLaplace.Scale
