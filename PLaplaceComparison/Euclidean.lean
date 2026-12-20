module

public import PLaplaceComparison.Radial
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section


/-!
# Entire positive Euclidean profiles

The preliminary flux and decay arguments of Lemmas 3.3, 3.4 and 4.11.
Throughout this file the radius function S is the identity, m = n-1,
and Y = -U'. All estimates follow from the radial equation. The mean
value theorem on [r,2r] replaces the dyadic integral in the paper.
-/

open Set Filter Topology

namespace PLaplace.Radial

variable {m : ℕ} {p : ℝ} {U Y f : ℝ → ℝ}
variable (h : Radial m p id f U Y)

include h

theorem euclidean_antitone : AntitoneOn U (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) h.cu
  · rw [interior_Ici]
    exact fun r hr => (h.du r hr).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro r hr
    rw [(h.du r hr).deriv]
    exact neg_nonpos.mpr (h.nonneg _ (le_of_lt hr))

theorem euclidean_le {r : ℝ} (hr : 0 < r) : U r ≤ U 0 :=
  h.euclidean_antitone le_rfl hr.le hr.le

theorem euclidean_flux_cont :
    ContinuousOn (fun x => x ^ m * Y x ^ (p - 1)) (Ici (0 : ℝ)) :=
  (continuousOn_id.pow m).mul
    (h.cy.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr h.hp.le)))

theorem euclidean_flux_strict :
    StrictMonoOn (fun x => x ^ m * Y x ^ (p - 1)) (Ici (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) h.euclidean_flux_cont
  rw [interior_Ici]
  intro x hx
  have hd : HasDerivAt (fun t => t ^ m * Y t ^ (p-1)) (x ^ m * f (U x)) x :=
    h.flux x hx
  rw [hd.deriv]
  exact mul_pos (pow_pos hx _) (h.fpos _ (h.pos _ (le_of_lt hx)))

theorem speed_pos_of_euclidean {r : ℝ} (hr : 0 < r) : 0 < Y r := by
  have H := h.euclidean_flux_strict le_rfl hr.le hr
  refine lt_of_le_of_ne (h.nonneg _ hr.le) ?_
  intro he
  simp [← he, Real.zero_rpow (sub_pos.mpr h.hp).ne', zero_pow h.hm.ne'] at H

theorem euclidean_strict : StrictAntiOn U (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) h.cu
  rw [interior_Ici]
  intro r hr
  rw [(h.du r hr).deriv]
  exact neg_neg_of_pos (h.speed_pos_of_euclidean hr)

/-- The lower bound on the flux follows by comparison with the constant
forcing term f(U(r)) on the interval [0,r]. -/
theorem euclidean_forcing {r : ℝ} (hr : 0 < r) :
    r * f (U r) ≤ ((m : ℝ) + 1) * Y r ^ (p - 1) := by
  let F := fun t : ℝ => ((m : ℝ) + 1) * (t ^ m * Y t ^ (p - 1)) -
    t ^ (m + 1) * f (U r)
  have hF : ContinuousOn F (Icc 0 r) := by
    exact (continuousOn_const.mul (h.euclidean_flux_cont.mono Icc_subset_Ici_self)).sub
      ((continuousOn_id.pow (m+1)).mul continuousOn_const)
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt F (((m : ℝ) + 1) * (x ^ m * f (U x)) -
        (((m : ℝ) + 1) * x ^ m) * f (U r)) x := by
    have hd₁ : HasDerivAt (fun t => t ^ m * Y t ^ (p-1)) (x ^ m * f (U x)) x :=
      h.flux x hx
    have hd₂ : HasDerivAt (fun t => t ^ (m+1)) (((m : ℝ) + 1) * x ^ m) x := by
      simpa using! (hasDerivAt_id' x).fun_pow (m+1)
    exact (hd₁.const_mul _).sub (hd₂.mul_const _)
  have hmono : MonotoneOn F (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hF
    · rw [interior_Icc]
      exact fun t ht => (hd t ht.1).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    have hle := h.fmono (h.pos r hr.le) (h.pos t ht.1.le)
      (h.euclidean_antitone ht.1.le hr.le ht.2.le)
    rw [(hd t ht.1).deriv, ← mul_assoc, sub_nonneg]
    exact mul_le_mul_of_nonneg_left hle
      (mul_nonneg (by positivity) (pow_nonneg ht.1.le _))
  have ho : F 0 = 0 := by simp [F, zero_pow h.hm.ne']
  have hpos := hmono (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  rw [ho] at hpos
  have hrr := sub_nonneg.mp hpos
  rw [pow_succ] at hrr
  apply le_of_mul_le_mul_left _ (pow_pos hr m)
  linarith only [hrr]

/-- A dyadic estimate for the speed, in power form. -/
theorem euclidean_dyadic {r : ℝ} (hr : 0 < r) :
    (r * Y r) ^ (p - 1) ≤ (2 : ℝ) ^ m * U r ^ (p - 1) := by
  have htt : r < 2 * r := by linarith
  have hsub : Icc r (2 * r) ⊆ Ici (0 : ℝ) := fun _ hx => hr.le.trans hx.1
  obtain ⟨t, ht, hmv⟩ := exists_hasDerivAt_eq_slope U (fun s => -Y s) htt
    (h.cu.mono hsub) (fun s hs => h.du _ (hr.trans hs.1))
  have ht0 := hr.trans ht.1
  have hty := h.speed_pos_of_euclidean ht0
  have hq := sub_pos.mpr h.hp
  have hrY : r * Y t ≤ U r := by
    rw [eq_div_iff (sub_pos.mpr htt).ne'] at hmv
    linarith [h.pos (2 * r) (hr.trans htt).le]
  have hf : Y r ^ (p - 1) ≤ 2 ^ m * Y t ^ (p - 1) := by
    apply le_of_mul_le_mul_left _ (pow_pos hr m)
    calc
      _ ≤ t ^ m * Y t ^ (p - 1) := (h.euclidean_flux_strict hr.le ht0.le ht.1).le
      _ ≤ (2 * r) ^ m * Y t ^ (p - 1) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ht0.le ht.2.le m) (Real.rpow_nonneg hty.le _)
      _ = _ := by rw [mul_pow]; ring
  rw [Real.mul_rpow hr.le (h.nonneg _ hr.le)]
  calc
    _ ≤ r ^ (p - 1) * (2 ^ m * Y t ^ (p - 1)) :=
      mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hr.le _)
    _ = 2 ^ m * (r * Y t) ^ (p - 1) := by
      rw [Real.mul_rpow hr.le hty.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hr.le hty.le) hrY hq.le) (by positivity)

theorem euclidean_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, r * Y r ≤ C * U r ∧
      r ^ p * f (U r) ≤ C * U r ^ (p-1) := by
  let a : ℝ := ((2 : ℝ) ^ m) ^ (p-1)⁻¹
  let b : ℝ := ((m : ℝ) + 1) * (2 : ℝ) ^ m
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨max a b, ha.trans_le (le_max_left _ _), ?_⟩
  intro r hr
  have hu := h.pos r hr.le
  have hy := h.speed_pos_of_euclidean hr
  have hq := sub_pos.mpr h.hp
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left a b) hu.le)
    apply (Real.rpow_le_rpow_iff (mul_pos hr hy).le (mul_pos ha hu).le hq).mp
    rw [Real.mul_rpow ha.le hu.le]
    unfold a
    rw [Real.rpow_inv_rpow (by positivity) hq.ne']
    exact h.euclidean_dyadic hr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right a b) (Real.rpow_nonneg hu.le _))
    have heq : r ^ p = r ^ (p-1) * r := by
      rw [Real.rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne']
    rw [heq, mul_assoc]
    calc
      _ ≤ r ^ (p-1) * (((m : ℝ)+1) * Y r ^ (p-1)) :=
        mul_le_mul_of_nonneg_left (h.euclidean_forcing hr) (Real.rpow_nonneg hr.le _)
      _ = ((m : ℝ)+1) * (r * Y r) ^ (p-1) := by
        rw [Real.mul_rpow hr.le hy.le]
        ring
      _ ≤ ((m : ℝ)+1) * (2 ^ m * U r ^ (p-1)) :=
        mul_le_mul_of_nonneg_left (h.euclidean_dyadic hr) (by positivity)
      _ = _ := by unfold b; ring

theorem euclidean_decay : Tendsto U atTop (𝓝 0) := by
  obtain ⟨C, hc, hC⟩ := h.euclidean_bounds
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact ha.trans (h.pos r hr)
  intro s hs
  have hfs := h.fpos s hs
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_gt_atTop (C * U 0 ^ (p - 1) / f s)] with r hr hl
  have hr0 := zero_lt_one.trans_le hr
  by_contra! hsr
  have h₁ := h.fmono hs (h.pos _ hr0.le) hsr
  have h₂ := mul_le_mul (Real.self_le_rpow_of_one_le hr h.hp.le) h₁ hfs.le
    (Real.rpow_nonneg hr0.le _)
  have h₃ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (h.pos _ hr0.le).le (h.euclidean_le hr0) (sub_nonneg.mpr h.hp.le)) hc.le
  exact (not_le.mpr ((div_lt_iff₀ hfs).mp hl)) (h₂.trans ((hC r hr0).2.trans h₃))

theorem euclidean_range : ∀ s ∈ Ioo 0 (U 0), ∃ r > 0, U r = s := by
  intro s hs
  obtain ⟨t, ht, hu⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h.euclidean_decay.eventually (gt_mem_nhds hs.1))).exists
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc' ht.le
    (h.cu.mono Icc_subset_Ici_self) (show s ∈ Icc (U t) (U 0) from ⟨le_of_lt hu, hs.2.le⟩)
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, heq⟩
  rintro rfl
  exact hs.2.ne heq.symm

/-- An entire positive solution of the Euclidean radial problem requires p < n. -/
theorem euclidean_subdimension : p < (m : ℝ) + 1 := by
  by_contra! hdim
  obtain ⟨C, hc, hC⟩ := h.euclidean_bounds
  have hy := h.speed_pos_of_euclidean zero_lt_one
  have hq := sub_pos.mpr h.hp
  obtain ⟨r, hr, hu⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (h.euclidean_decay.eventually (gt_mem_nhds (div_pos hy hc)))).exists
  have hr0 := zero_lt_one.trans hr
  have hpow : r ^ m ≤ r ^ (p - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr.le (by linarith)
  have hlower : Y 1 ≤ r * Y r := by
    apply (Real.rpow_le_rpow_iff hy.le (mul_nonneg hr0.le (h.nonneg _ hr0.le)) hq).mp
    rw [Real.mul_rpow hr0.le (h.nonneg _ hr0.le)]
    have hflux := (h.euclidean_flux_strict (show (0 : ℝ) ≤ 1 from zero_le_one) hr0.le hr).le
    simp only [one_pow, one_mul] at hflux
    exact hflux.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (h.nonneg _ hr0.le) _))
  exact (not_le.mpr ((lt_div_iff₀ hc).mp hu)) (by
    rw [mul_comm (U r)]
    exact hlower.trans (hC r hr0).1)

end PLaplace.Radial
