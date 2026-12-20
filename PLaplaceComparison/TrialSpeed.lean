module

public import PLaplaceComparison.Radial

@[expose] public section


/-!
# The integrated radial velocity at a trial source

For a continuous nonnegative source g, integrate the flux before taking
the power 1/(p-1). The mean value theorem bounds the quotient by tB,
including at a pole where the radial weight vanishes.
-/

namespace PLaplace.Existence
open Set Filter Topology

noncomputable def speed (m : ℕ) (p : ℝ) (S : ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  ((∫ x in (0:ℝ)..t, S x ^ m * g x) / S t ^ m) ^ ((p-1)⁻¹)

theorem speed_congr {m : ℕ} {p r : ℝ} {S g h : ℝ → ℝ}
    (hr : 0 ≤ r) (he : EqOn g h (Icc 0 r)) :
    speed m p S g r = speed m p S h r := by
  have eq : (∫ x in (0:ℝ)..r, S x ^ m * g x) = ∫ x in (0:ℝ)..r, S x ^ m * h x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]
    exact fun x hx => congrArg (fun z => S x ^ m * z) (he hx)
  unfold speed
  rw [eq]

theorem integral_from_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun t => ∫ x in (0:ℝ)..t, f x) (Ici 0) ∧
    ∀ t > 0, HasDerivAt (fun r => ∫ x in (0:ℝ)..r, f x) (f t) t := by
  let G (x : ℝ) := f (max x 0)
  let I (r : ℝ) := ∫ x in (0:ℝ)..r, G x
  have hc : Continuous G := hf.comp_continuous
    (continuous_id.max continuous_const) (fun x => le_max_right x 0)
  have hd (t : ℝ) : HasDerivAt I (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hi : Continuous I := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have he : EqOn (fun r => ∫ x in (0:ℝ)..r, f x) I (Ici 0) := by
    intro t ht
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show 0 ≤ t from ht)]
    intro x hx
    simp [G,max_eq_left hx.1]
  refine ⟨hi.continuousOn.congr he, ?_⟩
  intro t ht
  have he' : G t = f t := by simp [G,max_eq_left ht.le]
  rw [← he']
  exact (hd t).congr_of_eventuallyEq (he.eventuallyEq_of_mem (Ici_mem_nhds ht))

theorem flux_quotient_bounds {m : ℕ} {B : ℝ} {S g : ℝ → ℝ}
    (hc : ContinuousOn S (Ici 0)) (hs : ∀ t > 0, 0 < S t)
    (hm : MonotoneOn S (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hb : ∀ t ≥ 0, g t ∈ Icc 0 B) (t : ℝ) (ht : 0 ≤ t) :
    ((∫ x in (0:ℝ)..t, S x ^ m * g x) / S t ^ m) ∈ Icc 0 (t*B) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp
  obtain ⟨hi,hd⟩ := integral_from_zero ((hc.pow m).mul hg)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope
    (fun r => ∫ x in (0:ℝ)..r, S x ^ m * g x) (fun z => S z ^ m * g z) h
    (hi.mono Icc_subset_Ici_self) (fun x hx => hd x hx.1)
  simp only [intervalIntegral.integral_same,sub_zero] at he
  rw [eq_div_iff h.ne'] at he
  rw [← he]
  have hst := pow_pos (hs t h) m
  have hsz := pow_pos (hs z hz.1) m
  have hle := pow_le_pow_left₀ (hs z hz.1).le (hm hz.1.le h.le hz.2.le) m
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg hsz.le (hb _ hz.1.le).1) ht) hst.le,
    (div_le_iff₀ hst).mpr ?_⟩
  calc
    _ ≤ S t ^ m * B * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul hle (hb z hz.1.le).2 (hb z hz.1.le).1 hst.le) ht
    _ = _ := by ring

theorem speed_spec {m : ℕ} {p B : ℝ} {S g : ℝ → ℝ}
    (hp : 1 < p) (hc : ContinuousOn S (Ici 0)) (hs : ∀ t > 0, 0 < S t)
    (hm : MonotoneOn S (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hb : ∀ t ≥ 0, g t ∈ Icc 0 B) :
    ContinuousOn (speed m p S g) (Ici 0) ∧ speed m p S g 0 = 0 ∧
    (∀ t ≥ 0, speed m p S g t ∈ Icc 0 ((t*B)^((p-1)⁻¹))) ∧
    ∀ t > 0, HasDerivAt (fun r => S r ^ m * speed m p S g r ^ (p-1)) (S t ^ m * g t) t := by
  have hq := sub_pos.mpr hp
  have he := inv_pos.mpr hq
  have hbnd := flux_quotient_bounds (m := m) hc hs hm hg hb
  have h0 : speed m p S g 0 = 0 := by simp [speed,Real.zero_rpow he.ne']
  have hspeed (t : ℝ) (ht : 0 ≤ t) :
      speed m p S g t ∈ Icc 0 ((t*B)^((p-1)⁻¹)) :=
    ⟨Real.rpow_nonneg (hbnd t ht).1 _,Real.rpow_le_rpow (hbnd t ht).1 (hbnd t ht).2 he.le⟩
  obtain ⟨_,hd⟩ := integral_from_zero ((hc.pow m).mul hg)
  refine ⟨?_,h0,hspeed,?_⟩
  · intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with h | h
    · subst t
      have hlim : Tendsto (fun x : ℝ => (x * B)^((p-1)⁻¹)) (𝓝[≥] 0) (𝓝 0) := by
        have hh : Continuous (fun x : ℝ => (x * B)^((p-1)⁻¹)) :=
          (continuous_id.mul continuous_const).rpow_const (fun _ => Or.inr he.le)
        simpa only [zero_mul, Real.zero_rpow he.ne'] using
          (hh.continuousWithinAt (x := (0:ℝ)) (s := Ici 0)).tendsto
      unfold ContinuousWithinAt
      rw [h0]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hspeed x hx).1
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hspeed x hx).2
    exact (((hd t h).continuousAt.div ((hc.continuousAt (Ici_mem_nhds h)).pow m)
      (pow_pos (hs _ h) _).ne').rpow_const (Or.inr he.le)).continuousWithinAt
  intro t ht
  apply (hd t ht).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with r hr
  unfold speed
  rw [← Real.rpow_mul (hbnd r (le_of_lt hr)).1,inv_mul_cancel₀ hq.ne',
    Real.rpow_one,mul_div_cancel₀ _ (pow_pos (hs r hr) _).ne']
  rfl

end PLaplace.Existence
