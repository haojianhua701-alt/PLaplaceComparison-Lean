module

public import WeakRay

/-! # The first active radius of a nonnegative radial minorant -/

@[expose] public section
noncomputable section

namespace PLaplace.WeakRay
open Set MeasureTheory Existence
open scoped Interval

/-- Before the first radius where C + δJ becomes nonnegative,
the source must vanish. The double integral then vanishes at that
radius as well. This includes an identically vanishing source. -/
theorem barrier_first {m : ℕ} {p K R δ C : ℝ} {h : ℝ → ℝ}
    (hp : 1 < p) (hK : 0 ≤ K) (hR : 0 < R) (hh : ContinuousOn h (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ h t) (_hδ : 0 < δ)
    (hpos : ∀ t ∈ Ioo 0 R, 0 < h t → 0 ≤ C + δ * barrier m p K h t)
    (hfull : 0 ≤ C + δ * barrier m p K h R) : 0 ≤ C := by
  obtain ⟨_,_,_,hj,_⟩ := barrier_spec m hp hK hR hh hnn
  let S := {t : Icc (0:ℝ) R | 0 ≤ C + δ * barrier m p K h t}
  have hc : Continuous (fun t : Icc (0:ℝ) R => barrier m p K h t) :=
    continuousOn_iff_continuous_domRestrict.mp hj
  have hs : IsClosed S := isClosed_le continuous_const
    (continuous_const.add (continuous_const.mul hc))
  have hne : S.Nonempty := ⟨⟨R,hR.le,le_rfl⟩,hfull⟩
  obtain ⟨t,ht,hl⟩ := hs.isCompact.exists_isLeast hne
  have hz (x : ℝ) (hx : x ∈ Ioo 0 (t : ℝ)) : h x = 0 := by
    have hxR : x ∈ Ioo 0 R := ⟨hx.1,hx.2.trans_le t.property.2⟩
    have hxn : x ∈ Icc 0 R := ⟨hxR.1.le,hxR.2.le⟩
    apply le_antisymm _ (hnn x hxn)
    by_contra! hxp
    have he : (⟨x,hxn⟩ : Icc (0:ℝ) R) ∈ S := hpos x hxR hxp
    exact (not_le.mpr hx.2) (hl he)
  have hzero : barrier m p K h t = 0 := by
    rw [barrier_eq_double_integral,intervalIntegral.integral_of_le t.property.1,
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs'
    rw [intervalIntegral.integral_of_le hs'.1.le,integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by
        rw [hz x ⟨hx.1,hx.2.trans hs'.2⟩,mul_zero]),Real.zero_rpow (one_div_pos.mpr (sub_pos.mpr hp)).ne']
  change 0 ≤ C + δ * barrier m p K h t at ht
  rwa [hzero,mul_zero,add_zero] at ht

end PLaplace.WeakRay
end
