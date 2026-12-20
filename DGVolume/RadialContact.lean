module

public import MatchedRadius

@[expose] public section
noncomputable section
namespace PLaplace.Phase.Slide
open Set Function Filter Topology PLaplace.Flux PLaplace.Hyperbolic PLaplace.Existence

variable {m : ℕ} {p K r : ℝ} {f U Y V Z : ℝ → ℝ}
  (h : Radial m p (S K) f U Y) (g : Radial m p (S K) f V Z)
  (hK : 0 < K) (h0 : U 0 ≤ V 0)

include h g hK h0


variable (hbound : ∀ t ≥ 0, Y t ≤ Z (radius V (U t)))
include hbound

/-- Before a regular contact, comparison of the radii orders the two
heights. The difference of the spatial fluxes is then nonincreasing.
At contact the fluxes agree. This forces the reverse speed inequality,
which gives equality also at the pole. -/
theorem contact_initial (hr : 0 ≤ r) (hc : Y r = Z (radius V (U r))) :
    U 0 = V 0 := by
  have hmatch := radius_match h g hK h0 hr
  rcases hr.eq_or_lt with he|hr'
  · rw [← he,h.pole] at hc
    have ha := radius_match h g hK h0 le_rfl
    rcases ha.1.eq_or_lt with ht|ht
    · exact ha.2.symm.trans (congrArg V ht.symm)
    exact ((speed_pos g hK ht).ne hc).elim
  have har := contact_radius h g hK h0 hbound hr' hc
  rw [har] at hc hmatch
  have hu (t : ℝ) (ht : t ∈ Icc 0 r) : U t ≤ V t := by
    have hi := (radius_distance h g hK h0 hbound ht.1 ht.2).2
    rw [har] at hi
    have he := radius_match h g hK h0 ht.1
    exact he.2.ge.trans ((decreasing g hK).antitoneOn ht.1 he.1 (by linarith only [hi]))
  have hflux : AntitoneOn
      (fun t => S K t ^ m * Y t ^ (p-1) - S K t ^ m * Z t ^ (p-1)) (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact ((flux_continuous h hK).sub (flux_continuous g hK)).mono Icc_subset_Ici_self
    · rw [interior_Icc]
      exact fun t ht => ((h.flux _ ht.1).sub (g.flux _ ht.1)).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    apply ((h.flux _ ht.1).sub (g.flux _ ht.1)).deriv.trans_le
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
      (h.fmono (h.pos t ht.1.le) (g.pos t ht.1.le) (hu t (Ioo_subset_Icc_self ht)))
      (pow_pos (s_pos hK ht.1) m).le)
  have hv : AntitoneOn (fun t => U t - V t) (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ((h.cu.sub g.cu).mono Icc_subset_Ici_self)
    · rw [interior_Icc]
      exact fun t ht => ((h.du _ ht.1).sub (g.du _ ht.1)).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    apply ((h.du _ ht.1).sub (g.du _ ht.1)).deriv.trans_le
    rw [sub_nonpos,neg_le_neg_iff]
    have hz := hflux (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hr) ht.2.le
    dsimp only at hz
    rw [hc,sub_self] at hz
    exact (Real.rpow_le_rpow_iff (g.nonneg _ ht.1.le) (h.nonneg _ ht.1.le)
      (sub_pos.mpr h.hp)).mp (le_of_mul_le_mul_left (sub_nonneg.mp hz) (pow_pos (s_pos hK ht.1) m))
  have ht := hv (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
  dsimp only at ht
  rw [hmatch.2,sub_self] at ht
  exact h0.antisymm (sub_nonneg.mp ht)

omit h0 hbound in
theorem radial_uniqueness (hl : SourceLip f) (he : U 0 = V 0) :
    EqOn U V (Ici 0) ∧ EqOn Y Z (Ici 0) := by
  have hu (t : ℝ) (ht : 0 ≤ t) : U t = V t ∧ Y t = Z t := by
    have hq := (to_branch h).unique_to_endpoint (to_branch g)
      (fun x _ => (s_deriv hK x).continuousAt.continuousWithinAt)
      (fun _ hx => s_pos hK hx) hl he (show 0 < t+1 by linarith) (fun _ hi => h.pos _ hi.1)
    have hi : t ∈ Icc 0 (t+1) := ⟨ht,le_add_of_nonneg_right zero_le_one⟩
    exact ⟨hq.1 hi,hq.2 hi⟩
  exact ⟨fun _ ht => (hu _ ht).1,fun _ ht => (hu _ ht).2⟩

end PLaplace.Phase.Slide
end
