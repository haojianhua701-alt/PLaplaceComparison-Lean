module

public import PLaplaceComparison.Radial

@[expose] public section


/-!
# The radial weight at zero curvature

The quotient sinh(x)/x extends continuously to x = 0 with value one.
This gives joint continuity of the area radius in curvature parameter
and distance, including sequences that meet k = 0 or r = 0 infinitely often.
-/

namespace PLaplace.Existence
open Set Flux Filter Topology

noncomputable def weight (k t : ℝ) : ℝ := if k = 0 then t else S k t

@[simp] theorem weight_flat : weight 0 = id := by
  funext t
  simp [weight]

@[simp] theorem weight_zero (k : ℝ) : weight k 0 = 0 := by
  simp [weight,S]

theorem weight_hyperbolic {k : ℝ} (hk : 0 < k) : weight k = S k := by
  funext t
  simp [weight,hk.ne']

theorem weight_strictMono (k : ℝ) (hk : 0 ≤ k) : StrictMono (weight k) := by
  rcases hk.eq_or_lt with he | hp
  · rw [← he,weight_flat]
    exact strictMono_id
  rw [weight_hyperbolic hp]
  intro x y h
  exact div_lt_div_of_pos_right (Real.sinh_strictMono (mul_lt_mul_of_pos_left h hp)) hp

theorem weight_mono (k : ℝ) (hk : 0 ≤ k) : MonotoneOn (weight k) (Ici 0) :=
  (weight_strictMono k hk).monotone.monotoneOn _

theorem weight_pos (k : ℝ) (hk : 0 ≤ k) : ∀ t > 0, 0 < weight k t := by
  intro t ht
  simpa only [weight_zero] using weight_strictMono k hk ht

private noncomputable def sinhc (x : ℝ) := if x = 0 then 1 else Real.sinh x / x

private theorem sinhc_cont : Continuous sinhc := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply continuousWithinAt_compl_self.mp
    have ht : Tendsto (fun t : ℝ => Real.sinh t / t) (𝓝[≠] 0) (𝓝 1) := by
      simpa only [zero_add, Real.sinh_zero, Real.cosh_zero, sub_zero, smul_eq_mul,
        div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    unfold ContinuousWithinAt
    rw [show sinhc 0 = 1 by simp [sinhc]]
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (ite_eq_right (show t ≠ 0 from ht')).symm
  have hd : ContinuousAt (fun t : ℝ => Real.sinh t / t) x :=
    (Real.hasDerivAt_sinh x).continuousAt.div continuousAt_id hx
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with t ht
  exact ite_eq_right ht

private theorem weight_eq (k t : ℝ) : weight k t = sinhc (k*t) * t := by
  by_cases hk : k = 0
  · simp [hk,sinhc]
  by_cases ht : t = 0
  · simp [ht]
  rw [weight,sinhc,ite_eq_right hk,ite_eq_right (mul_ne_zero hk ht),S]
  field_simp


theorem weight_joint : Continuous (fun x : ℝ × ℝ => weight x.1 x.2) := by
  simp_rw [weight_eq]
  exact (sinhc_cont.comp (continuous_fst.mul continuous_snd)).mul continuous_snd

theorem weight_cont (k : ℝ) : Continuous (weight k) :=
  weight_joint.comp (continuous_const.prodMk continuous_id)

theorem weight_tendsto {ι : Type*} {l : Filter ι} {κ r : ι → ℝ} {k t : ℝ}
    (hk : Tendsto κ l (𝓝 k)) (ht : Tendsto r l (𝓝 t)) :
    Tendsto (fun i => weight (κ i) (r i)) l (𝓝 (weight k t)) :=
  (weight_joint.tendsto (k,t)).comp (hk.prodMk_nhds ht)

end PLaplace.Existence
