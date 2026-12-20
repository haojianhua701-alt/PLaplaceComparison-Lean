module

public import PLaplaceComparison.Energy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


/-!
# The logarithmic gradient obstruction for the exponential

For a positive radial branch with height b, put k = exp(b/p).
The derivative of r E(r), where E is the Euclidean energy, is bounded
above by exp(U(r)). This yields a uniform small-speed estimate at large
rescaled radii k r. At r = 1/k the speed is instead bounded below by
a fixed multiple of k. All estimates apply on the finite positive interval
of the given solution.
-/

noncomputable section
namespace PLaplace.InitialBranch

open Set

variable {m : ℕ} {p r k R : ℝ} {U Y : ℝ → ℝ}
variable (h : InitialBranch m p id Real.exp U Y)

include h

theorem exp_antitone (hu : ∀ t ∈ Icc 0 r, 0 < U t) : AntitoneOn U (Icc 0 r) := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 r) :=
    h.du x hx.1 (fun t ht => hu t ⟨ht.1, ht.2.trans hx.2.le⟩)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (h.cu.mono Icc_subset_Ici_self)
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  rw [(hd x hx).deriv]
  exact neg_nonpos.mpr (h.nonneg _ hx.1.le)

/-- The forcing term is bounded by the outgoing flux. -/
theorem exp_forcing (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    r * Real.exp (U r) ≤ ((m : ℝ) + 1) * Y r ^ (p-1) := by
  let F := fun x : ℝ => ((m : ℝ) + 1) * (x ^ m * Y x ^ (p-1)) -
    x ^ (m+1) * Real.exp (U r)
  have hc : ContinuousOn F (Icc 0 r) := by
    exact (continuousOn_const.mul ((continuousOn_id.pow m).mul
      ((h.cy.mono Icc_subset_Ici_self).rpow_const
        (fun _ _ => Or.inr (sub_nonneg.mpr h.hp.le))))).sub
      ((continuousOn_id.pow (m+1)).mul continuousOn_const)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 r) :
      HasDerivAt F (((m : ℝ)+1) * (x ^ m * Real.exp (U x)) -
        (((m : ℝ)+1) * x ^ m) * Real.exp (U r)) x := by
    have d := h.flux x hx.1 (fun t ht => hu t ⟨ht.1, ht.2.trans hx.2.le⟩)
    have e : HasDerivAt (fun t => t ^ (m+1)) (((m : ℝ)+1) * x ^ m) x := by
      simpa using hasDerivAt_pow (m+1) x
    exact (d.const_mul _).sub (e.mul_const _)
  have hm : MonotoneOn F (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(hd x hx).deriv, ← mul_assoc, sub_nonneg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (h.exp_antitone hu (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hr.le) hx.2.le))
      (mul_nonneg (by positivity) (pow_nonneg hx.1.le _))
  have ho : F 0 = 0 := by simp [F, zero_pow h.hm.ne']
  have hle := hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  rw [ho] at hle
  have hl := sub_nonneg.mp hle
  rw [pow_succ] at hl
  apply le_of_mul_le_mul_left _ (pow_pos hr m)
  linarith only [hl]

theorem exp_energy (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    (p-1)/p * Y r ^ p + Real.exp (U r) ≤ Real.exp (U 0) := by
  have he := h.energy_antitone hu (fun s _ => Real.hasDerivAt_exp s)
    (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  simpa only [h.pole, Real.zero_rpow (zero_lt_one.trans h.hp).ne', mul_zero, zero_add] using he

/-- A bound uniform in the initial height after rescaling by k. -/
theorem exp_speed_le (hk : 0 < k) (he : k ^ p = Real.exp (U 0))
    (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    Y r ≤ (p / (p-1)) ^ p⁻¹ * k := by
  have hp := zero_lt_one.trans h.hp
  have hq := sub_pos.mpr h.hp
  have hl : (p-1)/p * Y r ^ p ≤ Real.exp (U 0) := by
    linarith only [h.exp_energy hr hu, Real.exp_pos (U r)]
  apply (Real.rpow_le_rpow_iff (h.nonneg _ hr.le) (by positivity) hp).mp
  rw [Real.mul_rpow (by positivity) hk.le, Real.rpow_inv_rpow (by positivity) hp.ne',
    he, div_mul_eq_mul_div, le_div_iff₀ hq]
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hl
  linarith only [hl]

theorem exp_drop (hk : 0 < k) (he : k ^ p = Real.exp (U 0))
    (hR : 0 < R) (hu : ∀ t ∈ Ico 0 R, 0 < U t) :
    U 0 - U R ≤ R * ((p / (p-1)) ^ p⁻¹ * k) := by
  obtain ⟨x, hx, hmv⟩ := exists_hasDerivAt_eq_slope U (fun t => -Y t) hR
    (h.cu.mono Icc_subset_Ici_self)
    (fun t ht => h.du t ht.1 (fun s hs => hu s ⟨hs.1, hs.2.trans_lt ht.2⟩))
  have hy := h.exp_speed_le hk he hx.1 (fun t ht => hu t ⟨ht.1, ht.2.trans_lt hx.2⟩)
  rw [sub_zero, eq_div_iff hR.ne'] at hmv
  linarith only [hmv, mul_le_mul_of_nonneg_left hy hR.le]

/-- Integrate the inequality (r E)' ≤ exp(U) on [x,r] by the mean value theorem. -/
theorem exp_weighted_energy {x : ℝ} (hx : 0 < x) (hxr : x < r)
    (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    r * ((p-1)/p * Y r ^ p + Real.exp (U r)) ≤
      x * Real.exp (U 0) + r * Real.exp (U x) := by
  have hp := zero_lt_one.trans h.hp
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast h.hm
  let E := fun t => (p-1)/p * Y t ^ p + Real.exp (U t)
  let F := fun t => t * E t
  let G := fun t => E t + t * (-((m:ℝ)/t) * Y t ^ p)
  have hd (t : ℝ) (ht : t ∈ Icc x r) : HasDerivAt F (G t) t := by
    have hE := h.energy_deriv (hx.trans_le ht.1) (fun y hy => hu y ⟨hy.1, hy.2.trans ht.2⟩)
      (fun s _ => Real.hasDerivAt_exp s)
    simpa only [one_mul] using! (hasDerivAt_id' t).mul hE
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope F G hxr
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have ht0 := hx.trans ht.1
  have hle : G t ≤ Real.exp (U x) := by
    have hcoeff : (p-1)/p ≤ (m:ℝ) := ((div_le_one hp).mpr (by linarith)).trans hm
    have hsrc := Real.exp_le_exp.mpr
      (h.exp_antitone hu ⟨hx.le,hxr.le⟩ ⟨ht0.le,ht.2.le⟩ ht.1.le)
    have hred : t * (-((m : ℝ)/t) * Y t ^ p) = -(m:ℝ) * Y t ^ p := by field_simp
    unfold G E
    rw [hred]
    linarith only [hsrc, mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (h.nonneg _ ht0.le) p)]
  have h₁ := (div_le_iff₀ (sub_pos.mpr hxr)).mp (ht' ▸ hle : (F r - F x)/(r-x) ≤ _)
  have h₂ : F x ≤ x * Real.exp (U 0) := mul_le_mul_of_nonneg_left
    (h.exp_energy hx (fun t ht => hu t ⟨ht.1,ht.2.trans hxr.le⟩)) hx.le
  change F r ≤ _
  linarith only [h₁, h₂, mul_pos hx (Real.exp_pos (U x))]

omit h in
/-- In rescaled variables, the speed is small far from the pole.
The threshold is independent of the solution and its center value. -/
theorem exp_small_speed (m : ℕ) (hp : 1 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ A > 0, ∀ {U Y : ℝ → ℝ} {k r : ℝ}, InitialBranch m p id Real.exp U Y →
      0 < k → k ^ p = Real.exp (U 0) → 0 < r → A ≤ k * r →
      (∀ t ∈ Icc 0 r, 0 < U t) → Y r ≤ ε * k := by
  have hp' := zero_lt_one.trans hp
  have hq := sub_pos.mpr hp
  let D := (p / (p-1)) ^ p⁻¹
  let δ := min (1/2:ℝ) ((p-1)/p * ε ^ p / 2)
  have hd : 0 < D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ'' : 2 * δ ≤ (p-1)/p * ε ^ p := by
    linarith only [show δ ≤ (p-1)/p * ε ^ p / 2 from min_le_right _ _]
  refine ⟨((m:ℝ)+1) * D ^ (p-1) / δ^2, by positivity, ?_⟩
  intro U Y k r h hk he hr ha hu
  have hx := mul_pos hδ hr
  have hxr := mul_lt_of_lt_one_left hr hδ'
  have hux : ∀ t ∈ Icc 0 (δ*r), 0 < U t := fun t ht => hu t ⟨ht.1, ht.2.trans hxr.le⟩
  have hy : Y (δ*r) ≤ D*k := h.exp_speed_le hk he hx hux
  have hsource : Real.exp (U (δ*r)) ≤ δ * Real.exp (U 0) := by
    apply le_of_mul_le_mul_left _ hx
    calc
      _ ≤ ((m:ℝ)+1) * Y (δ*r) ^ (p-1) := h.exp_forcing hx hux
      _ ≤ ((m:ℝ)+1) * (D*k) ^ (p-1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (h.nonneg _ hx.le) hy hq.le) (by positivity)
      _ = ((m:ℝ)+1) * D ^ (p-1) * k ^ (p-1) := by rw [Real.mul_rpow hd.le hk.le, mul_assoc]
      _ ≤ k * r * δ^2 * k ^ (p-1) := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (sq_pos_of_pos hδ)).mp ha) (Real.rpow_nonneg hk.le _)
      _ = _ := by rw [Real.rpow_sub_one hk.ne', he]; field_simp
  have hE := h.exp_weighted_energy hx hxr hu
  have hvel : (p-1)/p * Y r ^ p ≤ 2 * δ * Real.exp (U 0) := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hE, mul_le_mul_of_nonneg_left hsource hr.le, mul_pos hr (Real.exp_pos (U r))]
  apply (Real.rpow_le_rpow_iff (h.nonneg _ hr.le) (mul_pos hε hk).le hp').mp
  apply le_of_mul_le_mul_left _ (div_pos hq hp')
  rw [Real.mul_rpow hε.le hk.le, he, ← mul_assoc]
  exact hvel.trans (mul_le_mul_of_nonneg_right hδ'' (Real.exp_pos _).le)

/-- Near the pole, the speed remains comparable to k. -/
theorem exp_speed_ge (hk : 0 < k) (he : k ^ p = Real.exp (U 0))
    (hu : ∀ t ∈ Icc 0 k⁻¹, 0 < U t) :
    (Real.exp (-((p / (p-1)) ^ p⁻¹)) / ((m:ℝ)+1)) ^ (p-1)⁻¹ * k ≤ Y k⁻¹ := by
  have hq := sub_pos.mpr h.hp
  have hr := inv_pos.mpr hk
  have hn : 0 < (m:ℝ)+1 := by positivity
  let D := (p / (p-1)) ^ p⁻¹
  have hdrop : U 0 - U k⁻¹ ≤ D := by
    have hd := h.exp_drop hk he hr (fun t ht => hu t ⟨ht.1, ht.2.le⟩)
    change U 0 - U k⁻¹ ≤ k⁻¹ * (D * k) at hd
    rwa [mul_comm D, inv_mul_cancel_left₀ hk.ne'] at hd
  have hl : Real.exp (-D) * Real.exp (U 0) ≤ Real.exp (U k⁻¹) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hdrop]
  apply (Real.rpow_le_rpow_iff (by positivity) (h.nonneg _ hr.le) hq).mp
  apply le_of_mul_le_mul_left _ hn
  rw [Real.mul_rpow (by positivity) hk.le, Real.rpow_inv_rpow (by positivity) hq.ne',
    ← mul_assoc, mul_div_cancel₀ _ hn.ne', Real.rpow_sub_one hk.ne', he]
  refine le_trans ?_ (h.exp_forcing hr hu)
  rw [← mul_div_assoc, ← inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left hl hr.le

/-- An endpoint bound in terms of any uniform speed bound past A/k. -/
theorem exp_crossing_distance {A ε T : ℝ}
    (hk : 0 < k) (he : k ^ p = Real.exp (U 0))
    (hT : 0 < T) (hzero : U T = 0) (hu : ∀ t ∈ Ico 0 T, 0 < U t)
    (ha : 0 < A) (hε : 0 < ε)
    (hb : 2 * A * (p / (p-1)) ^ p⁻¹ < U 0)
    (hsmall : ∀ r ∈ Ioo 0 T, A ≤ k*r → Y r ≤ ε*k) :
    U 0 / 2 < ε * k * T := by
  let D := (p / (p-1)) ^ p⁻¹
  have hp := zero_lt_one.trans h.hp
  have hq := sub_pos.mpr h.hp
  have hd : 0 < D := by unfold D; positivity
  have hdrop := h.exp_drop hk he hT hu
  rw [hzero, sub_zero] at hdrop
  change U 0 ≤ T * (D*k) at hdrop
  change 2 * A * D < U 0 at hb
  have hAT : A / k < T := by
    rw [div_lt_iff₀ hk]
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [hb, hdrop, mul_pos ha hd]
  have ha' := div_pos ha hk
  have hinit : U 0 / 2 < U (A / k) := by
    have hle := h.exp_drop hk he ha' (fun t ht => hu t ⟨ht.1,ht.2.trans hAT⟩)
    change U 0 - U (A/k) ≤ A/k * (D*k) at hle
    rw [mul_comm D, ← mul_assoc, div_mul_cancel₀ _ hk.ne'] at hle
    linarith only [hb,hle]
  obtain ⟨r,hr,hmv⟩ := exists_hasDerivAt_eq_slope U (fun t => -Y t) hAT
    (h.cu.mono (fun _ ht => ha'.le.trans ht.1))
    (fun r hr => h.du r (ha'.trans hr.1) (fun t ht => hu t ⟨ht.1, ht.2.trans_lt hr.2⟩))
  have hy := hsmall r ⟨ha'.trans hr.1,hr.2⟩
    (by rw [mul_comm]; exact ((div_lt_iff₀ hk).mp hr.1).le)
  rw [hzero, eq_div_iff (sub_pos.mpr hAT).ne'] at hmv
  linarith only [hinit, hmv, mul_le_mul_of_nonneg_right hy (sub_pos.mpr hAT).le,
    mul_pos (mul_pos hε hk) ha']

omit h in
/-- The logarithmic part of Proposition 3.6 on every sufficiently high
radial branch. The estimate fails at a strictly interior positive radius. -/
theorem exp_log_obstruction (m : ℕ) (hp : 1 < p) {C : ℝ} (hC : 0 < C) :
    ∃ B > 0, ∀ {U Y : ℝ → ℝ}, InitialBranch m p id Real.exp U Y → B < U 0 →
      ∃ R > 0, (∀ t ∈ Icc 0 (2 * R), 0 < U t) ∧
        ∃ r ∈ Ioo 0 R, C < R * |deriv (fun x => Real.log (U x)) r| := by
  have hp' := zero_lt_one.trans hp
  have hq := sub_pos.mpr hp
  let D := (p / (p-1)) ^ p⁻¹
  let d := (Real.exp (-D) / ((m:ℝ)+1)) ^ (p-1)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hD : 0 < D := by unfold D; positivity
  let ε := d / (6*C)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨A,ha,hsmall⟩ := exp_small_speed m hp hε
  refine ⟨max (3*D) (2*A*D), by positivity, ?_⟩
  intro U Y h hb
  have h₁ := (le_max_left _ _).trans_lt hb
  have h₂ := (le_max_right _ _).trans_lt hb
  let k := Real.exp (U 0) ^ p⁻¹
  have hk : 0 < k := by unfold k; positivity
  have he : k ^ p = Real.exp (U 0) := Real.rpow_inv_rpow (Real.exp_pos _).le hp'.ne'
  obtain ⟨T,hT,hzero,hu,_⟩ := h.cross_of_positive_lower_bound zero_lt_one
    (fun _ hs => Real.one_le_exp_iff.mpr hs.le)
  have hlarge := h.exp_crossing_distance hk he hT hzero hu ha hε h₂
    (fun r hr hkr => hsmall h hk he hr.1 hkr (fun t ht => hu t ⟨ht.1,ht.2.trans_lt hr.2⟩))
  have hratio : C * U 0 < T/3 * (d*k) := by
    unfold ε at hlarge
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hlarge
    linarith only [hlarge]
  have hr := inv_pos.mpr hk
  have hrt : k⁻¹ < T/3 := by
    have hle := h.exp_drop hk he hT hu
    rw [hzero, sub_zero] at hle
    change U 0 ≤ T * (D * k) at hle
    rw [← one_div, div_lt_iff₀ hk]
    apply lt_of_mul_lt_mul_right _ hD.le
    linarith only [hle, h₁]
  have hpt : ∀ t ∈ Icc 0 k⁻¹, 0 < U t :=
    fun t ht => hu t ⟨ht.1, ht.2.trans_lt (hrt.trans (by linarith only [hT]))⟩
  refine ⟨T/3, by positivity, fun t ht => hu t ⟨ht.1, ht.2.trans_lt (by linarith only [hT])⟩,
    k⁻¹, ⟨hr,hrt⟩, ?_⟩
  have hus := hpt _ (right_mem_Icc.mpr hr.le)
  have hu₀ := h.exp_antitone hpt (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  have hy : d*k ≤ Y k⁻¹ := h.exp_speed_ge hk he hpt
  rw [((h.du _ hr hpt).log hus.ne').deriv, abs_div, abs_neg, abs_of_pos hus,
    abs_of_nonneg (h.nonneg _ hr.le), ← mul_div_assoc, lt_div_iff₀ hus]
  exact (mul_le_mul_of_nonneg_left hu₀ hC.le).trans_lt
    (hratio.trans_le (mul_le_mul_of_nonneg_left hy (by positivity)))

end PLaplace.InitialBranch

end
