module

public import PLaplaceComparison.FirstZero
public import PLaplaceComparison.Scale

@[expose] public section


/-!
# Euclidean energy and the obstruction in Proposition 3.6

The energy comparison uses only the equation before the first zero.
In particular there is no Pohozaev sign assumption on the primitive.
-/

namespace PLaplace.InitialBranch

open Set Filter Topology

variable {m : ℕ} {p r R : ℝ} {f U Y J : ℝ → ℝ}
variable (h : InitialBranch m p id f U Y)

include h

/-- Remove the Euclidean area factor from the divergence equation. -/
theorem velocity_deriv (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    HasDerivAt (fun t => Y t ^ (p-1))
      (f (U r) - (m : ℝ) / r * Y r ^ (p-1)) r := by
  have hF : HasDerivAt (fun x => x ^ m * Y x ^ (p-1)) (r ^ m * f (U r)) r :=
    h.flux r hr hu
  have hd := hF.div (hasDerivAt_pow m r) (pow_ne_zero m hr.ne')
  have hm : r^(m-1) = r^m / r := by
    rw [eq_div_iff hr.ne', ← pow_succ, Nat.sub_add_cancel h.hm]
  rw [hm] at hd
  have he : (r^m * f (U r) * r^m - r^m * Y r ^ (p-1) * ((m : ℝ) * (r^m / r))) / (r^m)^2 =
      f (U r) - (m : ℝ)/r * Y r ^ (p-1) := by
    field_simp

  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  exact (mul_div_cancel_left₀ _ (pow_ne_zero m hx.ne')).symm

/-- Differentiate the kinetic term through the positive flux power.
No derivative of Y itself is used at the pole. -/
theorem energy_deriv (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t)
    (hJ : ∀ s > 0, HasDerivAt J (f s) s) :
    HasDerivAt (fun x => (p-1)/p * Y x ^ p + J (U x))
      (-((m : ℝ) / r) * Y r ^ p) r := by
  have hp := zero_lt_one.trans h.hp
  have hq := sub_pos.mpr h.hp
  have hy := h.positive_speed continuousOn_id (fun _ ht => ht) hr
    (fun t ht => hu t ⟨ht.1, ht.2.le⟩)
  have hd := ((h.velocity_deriv hr hu).rpow_const (p := p/(p-1))
    (Or.inl (Real.rpow_pos_of_pos hy (p-1)).ne')).const_mul ((p-1)/p)
  have he : (Y r ^ (p-1)) ^ (p/(p-1) - 1) = Y r := by
    rw [← Real.rpow_mul hy.le, show (p-1) * (p/(p-1)-1) = 1 by field_simp; ring,
      Real.rpow_one]
  rw [he] at hd
  have hk : HasDerivAt (fun t => (p-1)/p * Y t ^ p)
      (Y r * (f (U r) - (m : ℝ)/r * Y r ^ (p-1))) r := by
    have hcoef : (p-1)/p * ((f (U r) - (m : ℝ)/r * Y r ^ (p-1)) * (p/(p-1)) * Y r) =
        Y r * (f (U r) - (m : ℝ)/r * Y r ^ (p-1)) := by field_simp
    rw [hcoef] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    rw [← Real.rpow_mul (h.nonneg x hx.le), show (p-1)*(p/(p-1)) = p by field_simp]
  refine (hk.add ((hJ _ (hu _ (right_mem_Icc.mpr hr.le))).comp r (h.du r hr hu))).congr_deriv ?_
  rw [Real.rpow_sub_one hy.ne']
  field_simp
  ring

theorem energy_antitone (hu : ∀ t ∈ Icc 0 r, 0 < U t)
    (hJ : ∀ s > 0, HasDerivAt J (f s) s) :
    AntitoneOn (fun x => (p-1)/p * Y x ^ p + J (U x)) (Icc 0 r) := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 r) :=
    h.energy_deriv hx.1 (fun t ht => hu t ⟨ht.1, ht.2.trans hx.2.le⟩) hJ
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · have hj : ContinuousOn (fun x => J (U x)) (Icc 0 r) := by
      intro x hx
      exact (hJ _ (hu x hx)).continuousAt.comp_continuousWithinAt
        ((h.cu.mono Icc_subset_Ici_self) x hx)
    exact (continuousOn_const.mul ((h.cy.mono Icc_subset_Ici_self).rpow_const
      (fun _ _ => Or.inr (zero_lt_one.trans h.hp).le))).add hj
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  rw [(hd x hx).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) hx.1.le))
    (Real.rpow_nonneg (h.nonneg x hx.1.le) _)

theorem primitive_positive (h0 : J 0 = 0) (hc : ContinuousOn J (Ici 0))
    (hJ : ∀ s > 0, HasDerivAt J (f s) s) {s : ℝ} (hs : 0 < s) : 0 < J s := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope J f hs
    (hc.mono Icc_subset_Ici_self) (fun x hx => hJ x hx.1)
  rw [h0, sub_zero, sub_zero, eq_div_iff hs.ne'] at he
  rw [← he]
  exact mul_pos (h.fpos _ ht.1) hs

/-- Energy controls the speed everywhere before crossing. -/
theorem speed_bound (hr : 0 < r) (hu : ∀ t ∈ Icc 0 r, 0 < U t)
    (h0 : J 0 = 0) (hc : ContinuousOn J (Ici 0))
    (hJ : ∀ s > 0, HasDerivAt J (f s) s) :
    Y r ^ p ≤ p * J (U 0) / (p-1) := by
  have hp := zero_lt_one.trans h.hp
  have he := h.energy_antitone hu hJ (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  simp only [h.pole, Real.zero_rpow hp.ne', mul_zero, zero_add] at he
  have hj := h.primitive_positive h0 hc hJ (hu r (right_mem_Icc.mpr hr.le))
  rw [le_div_iff₀ (sub_pos.mpr h.hp)]
  have he' : (p-1)/p * Y r ^ p ≤ J (U 0) := by linarith only [he, hj]
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at he'
  linarith only [he']

/-- The endpoint itself may be the first zero. -/
theorem drop_bound (hR : 0 < R) (hu : ∀ t ∈ Ico 0 R, 0 < U t)
    (h0 : J 0 = 0) (hc : ContinuousOn J (Ici 0))
    (hJ : ∀ s > 0, HasDerivAt J (f s) s) :
    U 0 - U R ≤ R * (p * J (U 0) / (p-1)) ^ p⁻¹ := by
  have hp := zero_lt_one.trans h.hp
  have hq := sub_pos.mpr h.hp
  have hj := h.primitive_positive h0 hc hJ h.initial
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope U (fun t => -Y t) hR
    (h.cu.mono Icc_subset_Ici_self)
    (fun t ht => h.du t ht.1 (fun s hs => hu s ⟨hs.1, hs.2.trans_lt ht.2⟩))
  have hy := h.speed_bound hx.1 (fun s hs => hu s ⟨hs.1, hs.2.trans_lt hx.2⟩) h0 hc hJ
  rw [sub_zero, eq_div_iff hR.ne'] at he
  have hs : Y x ≤ (p * J (U 0) / (p-1)) ^ p⁻¹ := by
    apply (Real.rpow_le_rpow_iff (h.nonneg _ hx.1.le) (by positivity) hp).mp
    rwa [Real.rpow_inv_rpow (by positivity) hp.ne']
  linarith only [he, mul_le_mul_of_nonneg_left hs hR.le]

/-- Positivity on every ball smaller than the energy stopping distance. -/
theorem ball_positive (h0 : J 0 = 0) (hc : ContinuousOn J (Ici 0))
    (hJ : ∀ s > 0, HasDerivAt J (f s) s)
    (hR : R * (p * J (U 0) / (p-1)) ^ p⁻¹ < U 0) :
    ∀ t ∈ Icc 0 R, 0 < U t := by
  intro t ht
  rcases h.alternative continuousOn_id (fun _ hx => hx) with he | ⟨x,hx,hux,hu,_⟩
  · exact he.pos t ht.1
  have hdrop := h.drop_bound hx hu h0 hc hJ
  rw [hux, sub_zero] at hdrop
  have hp := zero_lt_one.trans h.hp
  have hq := sub_pos.mpr h.hp
  have hj := h.primitive_positive h0 hc hJ h.initial
  apply hu t
  refine ⟨ht.1, lt_of_not_ge ?_⟩
  intro hxt
  exact (not_le.mpr hR) (hdrop.trans (mul_le_mul_of_nonneg_right (hxt.trans ht.2)
    (by positivity)))

/-- Evaluating the height estimate at the center of one radial solution
forces a quantitative bound on its source-to-primitive ratio. -/
theorem center_obstruction {C : ℝ}
    (h0 : J 0 = 0) (hc : ContinuousOn J (Ici 0))
    (hJ : ∀ s > 0, HasDerivAt J (f s) s)
    (hest : ∀ R > 0, (∀ t ∈ Icc 0 (2 * R), 0 < U t) →
      R ^ p * Scale.H f p (U 0) ≤ C ^ p) :
    U 0 * f (U 0) / J (U 0) ≤ 3 ^ p * p * C ^ p / (p-1) := by
  have hp := zero_lt_one.trans h.hp
  have hq := sub_pos.mpr h.hp
  have hb := h.initial
  have hj := h.primitive_positive h0 hc hJ hb
  let D := (p * J (U 0) / (p-1)) ^ p⁻¹
  have hd : 0 < D := by unfold D; positivity
  let R := U 0 / (3 * D)
  have hr : 0 < R := by unfold R; positivity
  have ht : 2 * R * D < U 0 := by
    change 2 * (U 0 / (3 * D)) * D < U 0
    rw [mul_assoc, ← div_div, div_mul_cancel₀ _ hd.ne']
    linarith only [hb]
  have hest' := hest R hr (h.ball_positive h0 hc hJ ht)
  have hd' : D ^ p = p * J (U 0) / (p-1) := Real.rpow_inv_rpow (by positivity) hp.ne'
  have hcoef : R ^ p * Scale.H f p (U 0) =
      (U 0 * f (U 0) / J (U 0)) * (p-1) / (3 ^ p * p) := by
    unfold R Scale.H
    rw [Real.div_rpow hb.le (by positivity), Real.mul_rpow (by norm_num) hd.le,
        hd', Real.rpow_sub_one hb.ne']
    have hb' := Real.rpow_pos_of_pos hb p
    have h3 := Real.rpow_pos_of_pos (show (0 : ℝ) < 3 by norm_num) p
    field_simp

  rw [hcoef, div_le_iff₀ (by positivity)] at hest'
  rw [le_div_iff₀ hq]
  linarith only [hest']

end PLaplace.InitialBranch

namespace PLaplace.InitialBranch

open Set

variable {m : ℕ} {p : ℝ} {U Y : ℝ → ℝ}

/-- For an exponential source, the center estimate forces an upper
bound on the initial height, with the same constants for every branch. -/
theorem exp_center_obstruction (h : InitialBranch m p id Real.exp U Y) {C : ℝ}
    (hest : ∀ R > 0, (∀ t ∈ Icc 0 (2 * R), 0 < U t) →
      R ^ p * Scale.H Real.exp p (U 0) ≤ C ^ p) :
    U 0 < 3 ^ p * p * C ^ p / (p-1) := by
  let J := fun s => Real.exp s - 1
  have h0 : J 0 = 0 := by simp [J]
  have hc : ContinuousOn J (Ici 0) := (Real.continuous_exp.sub continuous_const).continuousOn
  have hJ (s : ℝ) (_ : 0 < s) : HasDerivAt J (Real.exp s) s :=
    (Real.hasDerivAt_exp s).sub_const 1
  refine lt_of_lt_of_le ?_ (h.center_obstruction h0 hc hJ hest)
  rw [lt_div_iff₀ (h.primitive_positive h0 hc hJ h.initial)]
  exact mul_lt_mul_of_pos_left (sub_lt_self _ zero_lt_one) h.initial

/-- Forcing bounded below by a positive constant excludes every entire
positive Euclidean branch. -/
theorem cross_of_positive_lower_bound {f : ℝ → ℝ} {c : ℝ}
    (h : InitialBranch m p id f U Y) (hc : 0 < c) (hf : ∀ s > 0, c ≤ f s) :
    ∃ R > 0, U R = 0 ∧ (∀ r ∈ Ico 0 R, 0 < U r) ∧
      0 < Y R ∧ HasDerivWithinAt U (-Y R) (Iic R) R := by
  apply (h.alternative continuousOn_id (fun _ hr => hr)).resolve_left
  intro he
  obtain ⟨C, hcp, hC⟩ := he.euclidean_bounds
  let r := max 1 (C * U 0 ^ (p-1) / c + 1)
  have hr : 1 ≤ r := le_max_left _ _
  have hr' := zero_lt_one.trans_le hr
  have hl : C * U 0 ^ (p-1) / c < r := (lt_add_one _).trans_le (le_max_right _ _)
  have hle := mul_le_mul (Real.self_le_rpow_of_one_le hr h.hp.le)
    (hf _ (he.pos r hr'.le)) hc.le (Real.rpow_nonneg hr'.le _)
  have hrp := Real.rpow_le_rpow (he.pos _ hr'.le).le (he.euclidean_le hr')
    (sub_nonneg.mpr h.hp.le)
  exact (not_le.mpr ((div_lt_iff₀ hc).mp hl))
    (hle.trans ((hC r hr').2.trans (mul_le_mul_of_nonneg_left hrp hcp.le)))

end PLaplace.InitialBranch
