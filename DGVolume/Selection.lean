module

public import PLaplaceCombined

/-!
# Weighted point selection for the local source estimate

The metric spaces can vary with the sequence. A maximum is attained on
each closed ball, with a quantitative height estimate at all smaller
scales. The lower bound for the selected scale is separated from the
geometric annulus comparison and the local gradient estimate.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Selection
open Set Metric Filter Topology Existence

variable {X : Type*} [MetricSpace X] {u : X → ℝ} {x y : X}
  {γ r l p a b c μ T K D R : ℝ} {f : ℝ → ℝ}

/-- A finite radius avoiding division by zero even when K and D vanish. -/
def radius (R K D : ℝ) : ℝ := (8 * (R⁻¹ + K + D))⁻¹

theorem radius_bounds (hR : 0 < R) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    0 < radius R K D ∧ radius R K D ≤ R/8 ∧ radius R K D * (K+D) ≤ 1/8 := by
  have h : 0 < R⁻¹ + K + D := by positivity
  have he : radius R K D * (R⁻¹ + K + D) = 1/8 := by
    unfold radius
    field_simp
  have hr : 0 < radius R K D := inv_pos.mpr (by positivity)
  refine ⟨hr,?_,?_⟩
  · have hb := (mul_le_mul_of_nonneg_left
      (show R⁻¹ ≤ R⁻¹ + K + D by linarith) hr.le).trans_eq he
    rw [← div_eq_mul_inv, div_le_iff₀ hR] at hb
    linarith
  exact (mul_le_mul_of_nonneg_left
    (show K+D ≤ R⁻¹ + K + D by linarith [inv_pos.mpr hR]) hr.le).trans_eq he

/-- Failure of a uniform bound produces a sequence at diverging initial
scale. The index type can include the manifold, solution and chosen point. -/
theorem failure_sequence {A : Type*} (R K D W : A → ℝ)
    (hR : ∀ i, 0 < R i) (hK : ∀ i, 0 ≤ K i) (hD : ∀ i, 0 ≤ D i)
    (hf : ¬ ∃ C > 0, ∀ i, W i ≤ C * ((R i)⁻¹ + K i + D i)) :
    ∃ s : ℕ → A, Tendsto (fun j =>
      radius (R (s j)) (K (s j)) (D (s j)) * W (s j)) atTop atTop := by
  push Not at hf
  choose s hs using fun j : ℕ => hf (8 * ((j:ℝ)+1)) (by positivity)
  refine ⟨s, tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ)) ?_ tendsto_natCast_atTop_atTop⟩
  intro j
  have h : 0 < (R (s j))⁻¹ + K (s j) + D (s j) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (inv_pos.mpr (hR _)) (hK _)) (hD _)
  rw [radius, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 8 * ((R (s j))⁻¹ + K (s j) + D (s j)))]
  linarith only [h,hs j]

/-- The data attached to a selected point record the exact maximum
property and the unused radius l. -/
structure Pick (u : X → ℝ) (γ r : ℝ) (y x : X) (l : ℝ) : Prop where
  pos : 0 < l
  eq : l = r - dist x y
  val : 0 < u x
  maximal : ∀ z ∈ closedBall y r, (r - dist z y) ^ (2*γ) * u z ≤ l ^ (2*γ) * u x

theorem exists_pick [ProperSpace X] (hγ : 0 < γ) (hr : 0 < r)
    (hu : 0 < u y) (hc : ContinuousOn u (closedBall y r)) :
    ∃ x : X, ∃ l : ℝ, Pick u γ r y x l := by
  have hpow : Continuous (fun z => (r - dist z y) ^ (2*γ)) :=
    (continuous_const.sub (continuous_id.dist continuous_const)).rpow_const
      (fun _ => Or.inr (by positivity))
  have hy : y ∈ closedBall y r := mem_closedBall_self hr.le
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall y r).exists_isMaxOn ⟨y,hy⟩
    (hpow.continuousOn.mul hc)
  have hm' (z : X) (hz : z ∈ closedBall y r) :
      (r - dist z y) ^ (2*γ) * u z ≤ (r - dist x y) ^ (2*γ) * u x := hm hz
  have hp := hm' y hy
  rw [dist_self, sub_zero] at hp
  have hv := (mul_pos (Real.rpow_pos_of_pos hr _) hu).trans_le hp
  have hl : 0 < r - dist x y := by
    refine (sub_nonneg.mpr (mem_closedBall.mp hx)).lt_of_ne ?_
    intro he
    rw [← he, Real.zero_rpow (by positivity : 2*γ ≠ 0), zero_mul] at hv
    exact hv.false
  exact ⟨x,_,hl,rfl,pos_of_mul_pos_right hv (Real.rpow_nonneg hl.le _),hm'⟩

namespace Pick
variable (h : Pick u γ r y x l)
include h

theorem le_radius : l ≤ r := h.eq.trans_le (sub_le_self _ dist_nonneg)

theorem interior : x ∈ ball y r := mem_ball.mpr (sub_pos.mp (h.eq ▸ h.pos))

theorem weighted : r ^ (2*γ) * u y ≤ l ^ (2*γ) * u x := by
  simpa only [dist_self, sub_zero] using
    h.maximal y (mem_closedBall_self (h.pos.le.trans h.le_radius))

theorem height (hγ : 0 < γ) : u y ≤ u x := by
  have hr := h.pos.trans_le h.le_radius
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hr (2*γ))
  exact h.weighted.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow h.pos.le h.le_radius (by positivity)) h.val.le)

theorem nearby (hγ : 0 < γ) {δ : ℝ} (hδ : δ < 1)
    (z : X) (hz : dist z x ≤ δ * l) :
    z ∈ ball y r ∧ u z / u x ≤ (1-δ) ^ (-(2*γ)) := by
  have he : (1-δ) * l ≤ r - dist z y := by
    rw [h.eq] at hz ⊢
    linarith only [hz,dist_triangle z x y]
  have hp := mul_pos (sub_pos.mpr hδ) h.pos
  have hzy : z ∈ ball y r := mem_ball.mpr (sub_pos.mp (hp.trans_le he))
  refine ⟨hzy, ?_⟩
  have h1 := Real.rpow_pos_of_pos (sub_pos.mpr hδ) (2*γ)
  have h2 := Real.rpow_pos_of_pos h.pos (2*γ)
  have hw := h.maximal z (ball_subset_closedBall hzy)
  have hb := Real.rpow_le_rpow hp.le he (by positivity : 0 ≤ 2*γ)
  rw [Real.mul_rpow (sub_pos.mpr hδ).le h.pos.le] at hb
  rw [Real.rpow_neg (sub_pos.mpr hδ).le, ← one_div, div_le_div_iff₀ h.val h1, one_mul]
  rcases le_or_gt (u z) 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 h1.le).trans h.val.le
  apply le_of_mul_le_mul_left _ h2
  convert (mul_le_mul_of_nonneg_right hb h0.le).trans hw using 1
  ring

theorem doubling (hγ : 0 < γ) (z : X) (hz : z ∈ closedBall x (l/2)) :
    z ∈ ball y r ∧ u z ≤ (2:ℝ) ^ (2*γ) * u x := by
  obtain ⟨hy,hb⟩ := h.nearby hγ (δ := 1/2) (by norm_num) z
    (by linarith only [mem_closedBall.mp hz])
  rw [show (1:ℝ)-1/2 = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num),
    Real.rpow_neg (by norm_num), inv_inv] at hb
  exact ⟨hy, (div_le_iff₀ h.val).mp hb⟩

theorem normalized_ball (hγ : 0 < γ) (hμ : 0 < μ) (hT : 1 < T) (he : T^2 = l*μ)
    (z : X) (hz : μ * dist z x ≤ T) :
    z ∈ ball y r ∧ u z / u x ≤ (1-T⁻¹) ^ (-(2*γ)) := by
  apply h.nearby hγ (inv_lt_one_of_one_lt₀ hT) z
  rw [← div_eq_inv_mul, le_div_iff₀ (zero_lt_one.trans hT)]
  apply le_of_mul_le_mul_right _ hμ
  calc
    _ = (μ * dist z x) * T := by ring
    _ ≤ T * T := mul_le_mul_of_nonneg_right hz (zero_lt_one.trans hT).le
    _ = _ := (sq T).symm.trans he

end Pick

/-- Quantitative alternative used in the bounded-scale contradiction.
The factor a μ(a) is monotone even when μ itself is decreasing. -/
theorem scale_lower (hp : 1 < p) (hγ : 0 < γ) (hr : 0 < r) (hl : 0 < l)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hf : ∀ s > 0, 0 < f s) (hm : MonotoneOn f (Ioi 0))
    (hw : r ^ (2*γ) * a ≤ l ^ (2*γ) * b)
    (hcmp : c * b * (l/r) ^ γ ≤ a) :
    c ^ γ⁻¹ * c^2 * (r * factor f p a) ≤ l * factor f p b := by
  have hb := ha.trans_le hab
  let w := (l/r) ^ γ
  have hw0 : 0 < w := Real.rpow_pos_of_pos (div_pos hl hr) _
  have he : a ≤ w^2 * b := by
    have he' : w^2 = l ^ (2*γ) / r ^ (2*γ) := by
      unfold w
      rw [← Real.rpow_two, ← Real.rpow_mul (div_pos hl hr).le, mul_comm γ,
        Real.div_rpow hl.le hr.le]
    rw [he', div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hr _), mul_comm a]
    exact hw
  change c * b * w ≤ a at hcmp
  have hcw : c ≤ w := by
    apply le_of_mul_le_mul_right _ (mul_pos hb hw0)
    convert hcmp.trans he using 1 <;> ring
  have hcb : c^2 * b ≤ a := by
    simpa only [sq, mul_right_comm c b] using
      (mul_le_mul_of_nonneg_left hcw (mul_pos hc hb).le).trans hcmp
  have hcr : c ^ γ⁻¹ * r ≤ l := by
    have hh := Real.rpow_le_rpow hc.le hcw (inv_pos.mpr hγ).le
    rw [show w ^ γ⁻¹ = l/r from Real.rpow_rpow_inv (div_pos hl hr).le hγ.ne'] at hh
    exact (le_div_iff₀ hr).mp hh
  have hmon : a * factor f p a ≤ b * factor f p b := by
    rw [factor_mul hp ha hf, factor_mul hp hb hf]
    exact Real.rpow_le_rpow (mul_pos ha (hf _ ha)).le
      (mul_le_mul hab (hm ha hb hab) (hf _ ha).le hb.le)
      (inv_pos.mpr (zero_lt_one.trans hp)).le
  have hac : c^2 * factor f p a ≤ factor f p b := by
    apply le_of_mul_le_mul_left _ hb
    convert (mul_le_mul_of_nonneg_right hcb (factor_pos ha hf).le).trans hmon using 1
    ring
  calc
    _ = (c ^ γ⁻¹ * r) * (c^2 * factor f p a) := by ring
    _ ≤ _ := mul_le_mul hcr hac (mul_nonneg (sq_nonneg _) (factor_pos ha hf).le) hl.le

end PLaplace.Selection
