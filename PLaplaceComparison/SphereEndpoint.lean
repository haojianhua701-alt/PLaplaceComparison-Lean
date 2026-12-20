module

public import PLaplaceComparison.Conformal

@[expose] public section


/-!
# The spherical defect for 1 < p ≤ 2

At fixed height the scalar remainder is D(y) = sphere p a b y.
The domain of regular slopes is (0,1]. Zero is a limit point and
does not belong to this domain. The statements below concern the real
interval alone. They make no assumption about realization of slopes by
solutions of a PDE.
-/

namespace PLaplace.Conformal
open Filter Topology Set

variable {p a b y : ℝ}

private theorem lower_bound_at_zero {D : ℝ → ℝ} {L c : ℝ}
    (h : Tendsto D (𝓝[>] 0) (𝓝 L)) (hc : c ∈ lowerBounds (D '' Ioc 0 1)) :
    c ≤ L := by
  apply ge_of_tendsto h
  have hi : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  exact hi.mono (fun x hx => hc (mem_image_of_mem D hx))

/-- A positive regular slope gives strict inequality, even without an upper bound on p. -/
theorem sphere_sub_two_strict (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (hy : 0 < y) (hy' : y ≤ 1) : -b < sphere p a b y := by
  have hgap := gap_nonneg (zero_lt_one.trans hp) hy hy'
  unfold sphere
  linarith only [mul_nonneg ha.le hgap, mul_pos hb hy]

/-- The deficit converges to the missing endpoint value. -/
theorem sphere_sub_two_limit (hp : p < 2) (a b : ℝ) :
    Tendsto (sphere p a b) (𝓝[>] 0) (𝓝 (-b)) := by
  have hq : 0 < 1 - p/2 := by linarith
  have hc : Continuous (sphere p a b) := by
    unfold sphere gap
    exact (continuous_const.mul
      ((continuous_id.rpow_const (fun _ => Or.inr hq.le)).sub continuous_id)).sub
        (continuous_const.mul (continuous_const.sub continuous_id))
  have h0 : sphere p a b 0 = -b := by
    simp [sphere, gap, Real.zero_rpow hq.ne']
  rw [← h0]
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- For 1 < p < 2 the greatest lower bound on the slope interval is
-b, and no regular slope attains it. -/
theorem sphere_sub_two_glb (hp : 1 < p) (hp' : p < 2) (ha : 0 < a) (hb : 0 < b) :
    IsGLB (sphere p a b '' Ioc 0 1) (-b) ∧ -b ∉ sphere p a b '' Ioc 0 1 := by
  refine ⟨⟨?_,fun _ hc => lower_bound_at_zero (sphere_sub_two_limit hp' a b) hc⟩, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (sphere_sub_two_strict hp ha hb hy.1 hy.2).le
  rintro ⟨y,hy,he⟩
  exact (sphere_sub_two_strict hp ha hb hy.1 hy.2).ne' he

/-- The scalar expression is affine at p = 2. -/
theorem sphere_two (a b y : ℝ) : sphere 2 a b y = (a-b)*(1-y) := by
  unfold sphere gap
  rw [show (1:ℝ)-2/2=0 by norm_num, Real.rpow_zero]
  ring

theorem sphere_two_glb (a b : ℝ) :
    IsGLB (sphere 2 a b '' Ioc 0 1) (min 0 (a-b)) := by
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    rw [sphere_two]
    rcases le_total b a with h | h
    · rw [min_eq_left (sub_nonneg.mpr h)]
      exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy.2)
    rw [min_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hy.1.le]
  intro c hc
  refine le_min ?_ ?_
  · simpa only [sphere_one] using hc
      (mem_image_of_mem (sphere 2 a b) (right_mem_Ioc.mpr zero_lt_one))
  apply lower_bound_at_zero _ hc
  have hc' : Continuous (sphere 2 a b) := by
    simp_rw [show sphere 2 a b = fun y => (a-b)*(1-y) from funext (sphere_two a b)]
    exact continuous_const.mul (continuous_const.sub continuous_id)
  have h0 : sphere 2 a b 0 = a-b := by rw [sphere_two,sub_zero,mul_one]
  rw [← h0]
  exact (hc'.tendsto 0).mono_left nhdsWithin_le_nhds

/-- If a = b every regular slope realizes the infimum. If a > b the
only minimizer is one. If a < b the infimum is approached only at zero. -/
theorem sphere_two_eq_iff (a b : ℝ) (hy : 0 < y) :
    sphere 2 a b y = min 0 (a-b) ↔ a = b ∨ (b < a ∧ y = 1) := by
  rw [sphere_two]
  rcases lt_trichotomy a b with h|h|h
  · rw [min_eq_right (sub_nonpos.mpr h.le)]
    have hs : a-b < (a-b)*(1-y) := by
      linarith only [mul_neg_of_neg_of_pos (sub_neg.mpr h) hy]
    simp [hs.ne',h.ne,not_lt.mpr h.le]
  · simp [h]
  rw [min_eq_left (sub_nonneg.mpr h.le)]
  rw [mul_eq_zero, or_iff_right (sub_pos.mpr h).ne', sub_eq_zero, or_iff_right h.ne',
    and_iff_right h]
  exact eq_comm

theorem sphere_two_threshold (a b : ℝ) :
    (∀ y : ℝ, 0 < y → y ≤ 1 → 0 ≤ sphere 2 a b y) ↔ b ≤ a := by
  constructor
  · intro h
    have he := h (1/2) (by norm_num) (by norm_num)
    rw [sphere_two] at he
    linarith
  intro h y _ hy
  rw [sphere_two]
  exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)

end PLaplace.Conformal
