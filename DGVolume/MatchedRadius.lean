module

public import RadialEnvelope

@[expose] public section
noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K r : ℝ} {f U Y V Z : ℝ → ℝ}
  (h : Radial m p (S K) f U Y) (g : Radial m p (S K) f V Z)
  (hK : 0 < K) (h0 : U 0 ≤ V 0)

include h g hK h0

theorem radius_match {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ radius V (U x) ∧ V (radius V (U x)) = U x :=
  radius_right ⟨h.pos _ hx,((decreasing h hK).antitoneOn le_rfl hx hx).trans h0⟩
    g.cu (tendsto_zero g hK)

theorem radius_match_pos {x : ℝ} (hx : 0 < x) :
    0 < radius V (U x) :=
  radius_pos ⟨h.pos _ hx.le,(decreasing h hK le_rfl hx.le hx).trans_le h0⟩
    g.cu (tendsto_zero g hK)

theorem match_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => radius V (U t)) (Y x / Z (radius V (U x))) x := by
  have hu : U x ∈ Ioo 0 (V 0) :=
    ⟨h.pos _ hx.le,(decreasing h hK le_rfl hx.le hx).trans_le h0⟩
  have hr := radius_match_pos h g hK h0 hx
  have hc := (radius_cont g.cu (decreasing g hK) (tendsto_zero g hK)).continuousAt
    (Ioc_mem_nhds hu.1 hu.2)
  have he : ∀ᶠ z in 𝓝 (U x), V (radius V z) = z := by
    filter_upwards [Ioc_mem_nhds hu.1 hu.2] with z hz
    exact (radius_right hz g.cu (tendsto_zero g hK)).2
  have hi := HasDerivAt.of_local_left_inverse hc (g.du _ hr)
    (neg_ne_zero.mpr (speed_pos g hK hr).ne') he
  exact (hi.comp x (h.du x hx)).congr_deriv (by rw [inv_neg,neg_mul_neg,div_eq_mul_inv,mul_comm])

variable (hbound : ∀ t ≥ 0, Y t ≤ Z (radius V (U t)))
include hbound

/-- The inverse model radius does not increase distances along a ray.
Continuity at the pole is sufficient, even if its derivative is singular. -/
theorem radius_distance {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ radius V (U y) - radius V (U x) ∧ radius V (U y) - radius V (U x) ≤ y-x := by
  have he {t : ℝ} (ht : 0 ≤ t) := radius_match h g hK h0 ht
  constructor
  · apply sub_nonneg.mpr
    by_contra! hh
    have hlt := decreasing g hK (he (hx.trans hxy)).1 (he hx).1 hh
    rw [(he hx).2,(he (hx.trans hxy)).2] at hlt
    exact (not_le.mpr hlt) ((decreasing h hK).antitoneOn hx (hx.trans hxy) hxy)
  have hd (t : ℝ) (ht : 0 < t) :=
    (match_deriv h g hK h0 ht).sub (hasDerivAt_id' t)
  have hm : AntitoneOn (fun t => radius V (U t) - t) (Ici (0:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact ((radius_cont g.cu (decreasing g hK) (tendsto_zero g hK)).comp
        h.cu (fun t ht => ⟨h.pos _ ht,((decreasing h hK).antitoneOn le_rfl ht ht).trans h0⟩)).sub
        continuousOn_id
    · rw [interior_Ici]
      exact fun t ht => (hd _ ht).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro t ht
    apply (hd _ ht).deriv.trans_le
    exact sub_nonpos.mpr ((div_le_one (speed_pos g hK (radius_match_pos h g hK h0 ht))).mpr
      (hbound _ (le_of_lt ht)))
  have hi : radius V (U y) - y ≤ radius V (U x) - x := hm hx (hx.trans hxy) hxy
  linarith only [hi]

/-- At a regular contact equality of the derivatives of the two flux
powers gives equality of the radial mean curvatures. -/
theorem contact_radius (hr : 0 < r) (hc : Y r = Z (radius V (U r))) :
    radius V (U r) = r := by
  let a := fun x => radius V (U x)
  have ha : 0 < a r := radius_match_pos h g hK h0 hr
  have hx : V (a r) = U r := (radius_match h g hK h0 hr.le).2
  have hy := speed_pos h hK hr
  have ha' : HasDerivAt a 1 r := by
    simpa only [← hc,div_self hy.ne'] using match_deriv h g hK h0 hr
  have hmax : IsLocalMax (fun t => Y t ^ (p-1) - Z (a t) ^ (p-1)) r := by
    change Y r = Z (a r) at hc
    filter_upwards [lt_mem_nhds hr] with t ht
    rw [hc,sub_self]
    exact sub_nonpos.mpr (Real.rpow_le_rpow (h.nonneg t ht.le) (hbound _ ht.le)
      (sub_nonneg.mpr h.hp.le))
  have hd := (speed_power_deriv h hK hr).sub ((speed_power_deriv g hK ha).comp r ha')
  have he := hd.deriv.symm.trans hmax.deriv_eq_zero
  change Y r = Z (a r) at hc
  rw [hx,← hc,mul_one] at he
  apply (shape_decreasing hK).injOn ha hr
  apply mul_left_cancel₀ (Nat.cast_pos.mpr h.hm : (0:ℝ) < m).ne'
  apply mul_right_cancel₀ (Real.rpow_pos_of_pos hy (p-1)).ne'
  exact (sub_right_inj.mp (sub_eq_zero.mp he)).symm

end PLaplace.Phase.Slide
end
