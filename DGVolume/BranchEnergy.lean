module

public import HeightDerivative

@[expose] public section

/-!
# Radial energy along the canonical continuation

At negative heights the integral equation uses the constant source f(0).
Extending the potential by its tangent at zero yields the same energy
identity on both sides of a crossing and at the crossing itself.
-/

noncomputable section
namespace PLaplace.Phase.Slide
open Set Filter Topology Existence Flux

variable {m : ℕ} {p t : ℝ}

def potential (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x in (0:ℝ)..s, f (max x 0)

def energy (d : Problem m p) (t : ℝ) : ℝ :=
  (p-1)/p * d.Y t ^ p + potential d.f (d.U t)

theorem potential_deriv (d : Problem m p) (s : ℝ) :
    HasDerivAt (potential d.f) (d.f (max s 0)) s := by
  have hc : Continuous (fun x => d.f (max x 0)) :=
    d.data.hf.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right x 0)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem potential_eq (f : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    potential f s = ∫ x in (0:ℝ)..s, f x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs]
  intro x hx
  exact congrArg f (max_eq_left hx.1)

/-- The upper clipping threshold is inactive for the fixed point on the
whole ray, including the part after the first zero. -/
theorem canonical_flux (d : Problem m p) (ht : 0 < t) :
    HasDerivAt (fun r => weight d.k r ^ m * d.Y r ^ (p-1))
      (weight d.k t ^ m * d.f (max (d.U t) 0)) t := by
  have hub : d.U t ≤ d.b := (d.fixed t ht.le).le.trans
    (height_le d.branch.cy d.branch.nonneg d.b ht.le)
  have hc := clip_cont d.data.hb d.data.hf
  have hb := clip_bounds d.data.hb d.data.hf d.data.hfpos d.data.hfm
  have hd := (speed_spec (m := m) d.data.hp d.data.hc d.data.hs d.data.hm
    (hc.comp_continuousOn d.cont) (fun x _ => hb (d.U x))).2.2.2 t ht
  change HasDerivAt (fun r => weight d.k r ^ m * d.Y r ^ (p-1))
    (weight d.k t ^ m * clip d.b d.f (d.U t)) t at hd
  rw [clip, min_eq_left (max_le hub d.data.hb.le)] at hd
  exact hd

theorem canonical_speed_power (d : Problem m p) (hk : 0 < d.k) (ht : 0 < t) :
    HasDerivAt (fun r => d.Y r ^ (p-1))
      (d.f (max (d.U t) 0) - (m:ℝ) * (C d.k t / S d.k t) * d.Y t ^ (p-1)) t := by
  have hs := s_pos hk ht
  have h := canonical_flux d ht
  rw [weight_hyperbolic hk] at h
  have hq := h.div (Hyperbolic.area_deriv hk d.data.dim ht) (pow_pos hs m).ne'
  have hd := hq.congr_of_eventuallyEq (f₁ := fun r => d.Y r ^ (p-1)) (by
    filter_upwards [lt_mem_nhds ht] with r hr
    exact (mul_div_cancel_left₀ _ (pow_pos (s_pos hk hr) m).ne').symm)
  convert hd using 1
  field_simp

theorem energy_deriv (d : Problem m p) (hk : 0 < d.k) (ht : 0 < t) (hy : 0 < d.Y t) :
    HasDerivAt (energy d) (-(m:ℝ) * (C d.k t / S d.k t) * d.Y t ^ p) t := by
  have hp := zero_lt_one.trans d.data.hp
  have hq := sub_pos.mpr d.data.hp
  have hd := ((canonical_speed_power d hk ht).rpow_const (p := p/(p-1))
    (Or.inl (Real.rpow_pos_of_pos hy (p-1)).ne')).const_mul ((p-1)/p)
  have he : (d.Y t ^ (p-1)) ^ (p/(p-1)-1) = d.Y t := by
    rw [← Real.rpow_mul hy.le, show (p-1)*(p/(p-1)-1) = 1 by field_simp; ring,
      Real.rpow_one]
  rw [he] at hd
  have hkin := hd.congr_of_eventuallyEq (f₁ := fun r => (p-1)/p * d.Y r ^ p) (by
    filter_upwards [lt_mem_nhds ht] with r hr
    rw [← Real.rpow_mul (d.branch.nonneg r hr.le), mul_div_cancel₀ _ hq.ne'])
  have hpot := (potential_deriv d (d.U t)).comp t (canonical_deriv d ht)
  refine (hkin.add hpot).congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne' p]
  field_simp
  ring

end PLaplace.Phase.Slide
