module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Pointwise conformal comparison

The input at a regular point is the scalar inverse-profile equation and the
normal component of the conformal change law. Here w is the squared length
of the gradient of the inverse profile, and B is the source divided by the
model speed to the power p - 1. Section 5 supplies the geometric inputs.
The minimization below takes place over the full interval of possible w.
Realizing every w by a radial solution is a separate geometric assertion.
-/

noncomputable section

namespace PLaplace.Conformal

/-- Gradient defect in the normal direction at a regular point. -/
def gap (p w : ℝ) : ℝ := w ^ (1 - p / 2) - w

/-- The scalar radial expression for a logarithmic conformal factor
with first and second derivatives d and dd. -/
def radial (n p h d dd : ℝ) : ℝ :=
  (p - 1) * dd + h * d + (n - p) / 2 * d ^ 2

/-- The signed change in the normal component after the unit vector rescaling. -/
def change (n p h d dd B w : ℝ) : ℝ :=
  -radial n p h d dd * w - d * B * gap p w

/-- Section 5, reduction of the normal component of the conformal change law.
The variable L denotes the ordinary Laplacian of v, N its normal Hessian. -/
theorem normal_identity (n p h d dd B w L N : ℝ) (hw : 0 < w)
    (htrace : L + (p - 2) * N =
      w ^ (1 - p / 2) * (h * w ^ (p / 2) + B * (1 - w ^ (p / 2)))) :
    -(p - 2) * (dd * w + d * N) - (dd * w + d * L) +
      (p - 2) * d ^ 2 * w - (n + p - 4) / 2 * d ^ 2 * w =
        change n p h d dd B w := by
  have hp : w ^ (1 - p / 2) * w ^ (p / 2) = w := by
    rw [← Real.rpow_add hw, sub_add_cancel, Real.rpow_one]
  unfold change radial gap
  linear_combination -d * htrace + (B - h) * d * hp

theorem gap_factor (p w : ℝ) (hw : 0 < w) :
    gap p w = w ^ (1 - p / 2) * (1 - w ^ (p / 2)) := by
  unfold gap
  rw [mul_sub, mul_one, ← Real.rpow_add hw, sub_add_cancel, Real.rpow_one]

theorem gap_nonneg {p w : ℝ} (hp : 0 < p) (hw : 0 < w) (h : w ≤ 1) :
    0 ≤ gap p w := by
  rw [gap_factor p w hw]
  exact mul_nonneg (Real.rpow_pos_of_pos hw _).le
    (sub_nonneg.mpr (Real.rpow_le_one hw.le h (by positivity)))

theorem gap_pos {p w : ℝ} (hp : 0 < p) (hw : 0 < w) (h : w < 1) :
    0 < gap p w := by
  rw [gap_factor p w hw]
  exact mul_pos (Real.rpow_pos_of_pos hw _)
    (sub_pos.mpr (Real.rpow_lt_one hw.le h (by positivity)))

@[simp] theorem gap_one (p : ℝ) : gap p 1 = 0 := by simp [gap]

/-- Theorem 1.6, the quantitative comparison at one regular point. -/
theorem normal_comparison {n p h d dd B w : ℝ} (hp : 0 < p)
    (hw : 0 < w) (hw' : w ≤ 1) (hB : 0 < B) (hd : d < 0)
    (hr : radial n p h d dd ≤ 0) :
    0 ≤ -d * B * gap p w ∧ -d * B * gap p w ≤ change n p h d dd B w := by
  refine ⟨mul_nonneg (mul_pos (neg_pos.mpr hd) hB).le (gap_nonneg hp hw hw'), ?_⟩
  unfold change
  linarith only [mul_nonneg (neg_nonneg.mpr hr) hw.le]

/-- Pointwise equality requires both saturation of the gradient bound and
vanishing of the radial curvature expression. -/
theorem normal_equality {n p h d dd B w : ℝ} (hp : 0 < p)
    (hw : 0 < w) (hw' : w ≤ 1) (hB : 0 < B) (hd : d < 0)
    (hr : radial n p h d dd ≤ 0) :
    change n p h d dd B w = 0 ↔ w = 1 ∧ radial n p h d dd = 0 := by
  constructor
  · intro he
    have hone : w = 1 := by
      by_contra hn
      have hpos := mul_pos (mul_pos (neg_pos.mpr hd) hB) (gap_pos hp hw (lt_of_le_of_ne hw' hn))
      exact (lt_irrefl 0) ((hpos.trans_le (normal_comparison hp hw hw' hB hd hr).2).trans_eq he)
    refine ⟨hone, ?_⟩
    simpa [change, hone] using he
  · rintro ⟨rfl, hzero⟩
    simp [change, hzero]

/-- Sharp conversion from the Ricci excess to the intermediate Schouten
excess. The variable e is its normal entry and tr is its trace. -/
theorem ricci_transfer {n p e tr : ℝ} (hn : 2 < n)
    (hp : (3 * n - 4) / (2 * n - 3) ≤ p) (hpn : p ≤ n)
    (he : 0 ≤ e) (ht : e ≤ tr) :
    0 ≤ ((p - 2) * e + (n - p) / (2 * (n - 1)) * tr) / (n - 2) := by
  have h₁ : 0 < 2 * n - 3 := by linarith
  have h₂ : 0 < 2 * (n - 1) := by linarith
  have hc : 0 ≤ p - 2 + (n - p) / (2 * (n - 1)) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ h₂]
    linarith only [(div_le_iff₀ h₁).mp hp]
  have ha := mul_nonneg hc he
  have hb := mul_nonneg (div_nonneg (sub_nonneg.mpr hpn) h₂.le) (sub_nonneg.mpr ht)
  exact div_nonneg (by linarith only [ha, hb]) (by linarith)

/-- The loss of nonnegativity in the Ricci conversion is already visible
when all the trace is in the chosen direction. -/
theorem ricci_transfer_below {n p : ℝ} (hn : 2 < n)
    (hp : p < (3 * n - 4) / (2 * n - 3)) :
    (p - 2 + (n - p) / (2 * (n - 1))) / (n - 2) < 0 := by
  have h₁ : 0 < 2 * n - 3 := by linarith
  have h₂ : 0 < 2 * (n - 1) := by linarith
  apply div_neg_of_neg_of_pos _ (by linarith)
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ h₂]
  linarith only [(lt_div_iff₀ h₁).mp hp]

/-! ## The round hemisphere -/

/-- Defect at fixed height for the spherical factor in Theorem 1.7(i).
The coefficients are a = K tanh(Kt) B and b = cₚ K² (1 + ρ²). -/
def sphere (p a b y : ℝ) : ℝ := a * gap p y - b * (1 - y)

@[simp] theorem sphere_one (p a b : ℝ) : sphere p a b 1 = 0 := by simp [sphere]

/-- A strict supporting line for negative real powers on the positive half-line. -/
theorem negative_power_tangent {x y q : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hne : y ≠ x) (hq : q < 0) :
    x ^ q + q * x ^ (q - 1) * (y - x) < y ^ q := by
  have hxy := div_pos hy hx
  have hlog := Real.log_lt_sub_one_of_pos hxy (mt (div_eq_one_iff_eq hx.ne').mp hne)
  have he := Real.add_one_le_exp (Real.log (y / x) * q)
  rw [← Real.rpow_def_of_pos hxy, Real.div_rpow hy.le hx.le] at he
  have hrat : 1 + (y / x - 1) * q < y ^ q / x ^ q := by
    linarith only [he, mul_lt_mul_of_neg_right hlog hq]
  rw [Real.rpow_sub_one hx.ne']
  calc
    _ = (1 + (y / x - 1) * q) * x ^ q := by field_simp
    _ < _ := (lt_div_iff₀ (Real.rpow_pos_of_pos hx q)).mp hrat

theorem sphere_tangent {p a b x y : ℝ} (hp : 2 < p) (ha : 0 < a)
    (hx : 0 < x) (hy : 0 < y) (hne : y ≠ x) :
    sphere p a b x + (b - a - (p - 2) * a / 2 * x ^ (-(p / 2))) * (y - x) <
      sphere p a b y := by
  have ht := negative_power_tangent hx hy hne (show 1 - p / 2 < 0 by linarith)
  rw [show 1 - p / 2 - 1 = -(p / 2) by ring] at ht
  unfold sphere gap
  linarith only [mul_lt_mul_of_pos_left ht ha]

/-- The boundary minimizer is strict even at p a = 2 b. -/
theorem sphere_positive {p a b y : ℝ} (hp : 2 < p) (ha : 0 < a)
    (hc : 2 * b ≤ p * a) (hy : 0 < y) (hy' : y < 1) :
    0 < sphere p a b y := by
  have ht := sphere_tangent (b := b) hp ha zero_lt_one hy hy'.ne
  rw [sphere_one, Real.one_rpow, mul_one, zero_add] at ht
  exact lt_of_le_of_lt (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) ht

/-- Explicit minimizer in the strict interior regime. -/
def center (p a b : ℝ) : ℝ := ((p - 2) * a / (2 * (b - a))) ^ (2 / p)

theorem center_properties {p a b : ℝ} (hp : 2 < p) (ha : 0 < a)
    (hc : p * a < 2 * b) :
    0 < center p a b ∧ center p a b < 1 ∧
    b - a - (p - 2) * a / 2 * (center p a b) ^ (-(p / 2)) = 0 := by
  have hp0 : 0 < p := by linarith
  have hn : 0 < (p - 2) * a := mul_pos (by linarith) ha
  have hd : 0 < b - a := by linarith
  have hq := div_pos hn (show 0 < 2 * (b - a) by positivity)
  have hlt : (p - 2) * a / (2 * (b - a)) < 1 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (b - a))]
    linarith
  unfold center
  refine ⟨Real.rpow_pos_of_pos hq _, Real.rpow_lt_one hq.le hlt (by positivity), ?_⟩
  rw [← Real.rpow_mul hq.le, show 2 / p * -(p / 2) = -1 by field_simp,
    Real.rpow_neg_one, inv_div]
  have hp₂ : p - 2 ≠ 0 := by linarith
  field_simp
  ring

theorem sphere_interior_unique {p a b y : ℝ} (hp : 2 < p) (ha : 0 < a)
    (hc : p * a < 2 * b) (hy : 0 < y) (hne : y ≠ center p a b) :
    sphere p a b (center p a b) < sphere p a b y := by
  obtain ⟨hx, _, hstat⟩ := center_properties hp ha hc
  have ht := sphere_tangent (b := b) hp ha hx hy hne
  simpa only [hstat, zero_mul, add_zero] using ht

/-- Minimizer on the interval of squared slopes from the manuscript. -/
def minimizer (p a b : ℝ) : ℝ := if 2 * b ≤ p * a then 1 else center p a b

/-- Theorem 1.7(i), the exact lower envelope and uniqueness of the minimizer. -/
theorem sphere_minimum {p a b : ℝ} (hp : 2 < p) (ha : 0 < a) :
    let x := minimizer p a b
    0 < x ∧ x ≤ 1 ∧ ∀ y : ℝ, 0 < y → y ≤ 1 →
      sphere p a b x ≤ sphere p a b y ∧ (sphere p a b x = sphere p a b y ↔ y = x) := by
  dsimp only [minimizer]
  split
  · rename_i hc
    refine ⟨zero_lt_one, le_rfl, ?_⟩
    intro y hy hy'
    rcases hy'.eq_or_lt with h | h
    · subst y; simp
    have hlt := sphere_positive hp ha hc hy h
    rw [sphere_one]
    exact ⟨hlt.le, iff_of_false hlt.ne h.ne⟩
  · rename_i hc
    have hlt := lt_of_not_ge hc
    obtain ⟨hx, hx', _⟩ := center_properties hp ha hlt
    refine ⟨hx, hx'.le, ?_⟩
    intro y hy _
    by_cases h : y = center p a b
    · subst y; simp
    have hstrict := sphere_interior_unique hp ha hlt hy h
    exact ⟨hstrict.le, iff_of_false hstrict.ne h⟩

/-- Necessity follows by an explicit violating slope in the interior regime. -/
theorem sphere_threshold {p a b : ℝ} (hp : 2 < p) (ha : 0 < a) :
    (∀ y : ℝ, 0 < y → y ≤ 1 → 0 ≤ sphere p a b y) ↔ 2 * b ≤ p * a := by
  constructor
  · intro h
    by_contra hn
    have hc := lt_of_not_ge hn
    obtain ⟨hx, hx', _⟩ := center_properties hp ha hc
    have hlt := sphere_interior_unique hp ha hc zero_lt_one hx'.ne'
    rw [sphere_one] at hlt
    exact (not_lt.mpr (h _ hx hx'.le)) hlt
  · intro hc y hy hy'
    rcases hy'.eq_or_lt with h | h
    · subst y; simp
    exact (sphere_positive hp ha hc hy h).le

/-! ## The hyperbolic ball -/

/-- The scalar remainder of the relative curvature inequality.
Here b = cₚ K² (ρ² - 1) and a = (log ρ)' B. -/
def ball (p a b w : ℝ) : ℝ := b * (1 - w) - a * gap p w

theorem gap_concave_bound {p w : ℝ} (hp : 0 < p) (hp' : p ≤ 2) (hw : 0 < w) :
    gap p w ≤ p / 2 * (1 - w) := by
  have h := rpow_one_add_le_one_add_mul_self (s := w - 1)
    (by linarith) (show 0 ≤ 1 - p / 2 by linarith) (by linarith)
  rw [show 1 + (w - 1) = w by ring] at h
  unfold gap
  linarith only [h]

/-- Theorem 1.7(ii), strictness away from the extremizing slope. -/
theorem ball_comparison {p a b w : ℝ} (hp : 0 < p) (hp' : p ≤ 2) (ha : 0 < a)
    (hc : a * p / 2 < b) (hw : 0 < w) (hw' : w ≤ 1) :
    0 ≤ ball p a b w ∧ (ball p a b w = 0 ↔ w = 1) := by
  rcases hw'.eq_or_lt with h | h
  · subst w; simp [ball]
  have hlt : 0 < ball p a b w := by
    unfold ball
    linarith only [mul_le_mul_of_nonneg_left (gap_concave_bound hp hp' hw) ha.le,
      mul_lt_mul_of_pos_right hc (sub_pos.mpr h)]
  exact ⟨hlt.le, iff_of_false hlt.ne' h.ne⟩

/-- At p > 2 the ball defect admits no uniform finite lower bound.
The witness can be taken arbitrarily close to the zero slope. -/
theorem ball_unbounded {p a b : ℝ} (hp : 2 < p) (ha : 0 < a) (L : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ w < ε ∧ ball p a b w < L := by
  let q := 1 - p / 2
  have hq : q < 0 := by unfold q; linarith
  let t := max 1 (max (ε ^ q) ((|b| + a - L) / a)) + 1
  have ht : max 1 (max (ε ^ q) ((|b| + a - L) / a)) < t :=
    lt_add_of_pos_right _ zero_lt_one
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht2 : max (ε ^ q) ((|b| + a - L) / a) < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht3 : (|b| + a - L) / a < t := lt_of_le_of_lt (le_max_right _ _) ht2
  have ht4 : ε ^ q < t := lt_of_le_of_lt (le_max_left _ _) ht2
  have ht0 := zero_lt_one.trans ht1
  let w := t ^ q⁻¹
  have hw : 0 < w := Real.rpow_pos_of_pos ht0 _
  have hw1 : w < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht1 (inv_lt_zero.mpr hq)
  have hwq : w ^ q = t := Real.rpow_inv_rpow ht0.le hq.ne
  have hwε : w < ε := (Real.rpow_inv_lt_iff_of_neg ht0 hε hq).mpr ht4
  refine ⟨w, hw, hw1, hwε, ?_⟩
  have hb : b * (1 - w) ≤ |b| :=
    calc
      _ ≤ |b| * (1 - w) := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  change b * (1 - w) - a * (w ^ q - w) < L
  rw [hwq]
  linarith only [hb, (div_lt_iff₀ ha).mp ht3, mul_lt_mul_of_pos_left hw1 ha]

/-! ## Applying the scalar estimates to the rescaled curvature entry

In the statements below r = ρ², A and A' denote the original and conformal
normal entries, and k = K². The identity for the space forms uses
q = K coth(Kt). For both factors the logarithmic derivative d satisfies
d' = q d + d². The positive d in the hemisphere formulas denotes its magnitude.
-/

/-- Theorem 1.6, the absolute comparison and a necessary condition for equality. -/
theorem absolute_comparison {n p h d dd B w r κ A A' : ℝ}
    (hp : 0 < p) (hw : 0 < w) (hw' : w ≤ 1) (hB : 0 < B) (hd : d < 0)
    (hr : radial n p h d dd ≤ 0) (hr' : 0 < r) (hA : -κ ≤ A)
    (hid : r * A' - A = change n p h d dd B w) :
    -κ / r ≤ A' ∧ (A' = -κ / r → w = 1 ∧ radial n p h d dd = 0 ∧ A = -κ) := by
  obtain ⟨hz, hb⟩ := normal_comparison hp hw hw' hB hd hr
  have hgap : 0 ≤ r * A' - A := hid.symm ▸ hz.trans hb
  constructor
  · rw [div_le_iff₀ hr']
    linarith only [hA, hgap]
  · intro he
    have hx := (eq_div_iff hr'.ne').mp he
    have heq : change n p h d dd B w = 0 := by linarith only [hA, hgap, hx, hid]
    obtain ⟨hw₁, hrad⟩ := (normal_equality hp hw hw' hB hd hr).mp heq
    exact ⟨hw₁, hrad, by linarith only [hx, hid, heq]⟩

/-- The common scalar radial identity for the hemisphere and the ball. -/
theorem space_form_radial (n p q d : ℝ) :
    radial n p ((n - 1) * q) d (q * d + d ^ 2) =
      (n + p - 2) / 2 * (2 * q * d + d ^ 2) := by
  unfold radial
  ring

/-- Scalar reduction of the hemisphere comparison. The second input is
K²(1 + ρ²) = 2 K² - K² tanh²(Kt). -/
theorem hemisphere_identity {n p q d B w k r A A' : ℝ}
    (hq : q * d = k) (hr : k * (1 + r) = 2 * k - d ^ 2)
    (hchange : r * A' - A = change n p ((n - 1) * q) (-d) (q * (-d) + (-d) ^ 2) B w) :
    r * (A' - (n + p - 2) / 2 * k) =
      A + (n + p - 2) / 2 * k + sphere p (d * B) ((n + p - 2) / 2 * k * (1 + r)) w := by
  unfold change at hchange
  rw [space_form_radial] at hchange
  unfold sphere
  linear_combination hchange + (n + p - 2) * w * hq - (n + p - 2) / 2 * w * hr

/-- Theorem 1.7(i), pointwise normal curvature bound, with the equality test
written in terms of the two scalar defects. -/
theorem hemisphere_bound {n p q d B w k r A A' : ℝ}
    (hp : 2 < p) (hd : 0 < d) (hB : 0 < B) (hw : 0 < w) (hw' : w ≤ 1)
    (hq : q * d = k) (hr : k * (1 + r) = 2 * k - d ^ 2)
    (hA : 0 ≤ A + (n + p - 2) / 2 * k)
    (hchange : r * A' - A = change n p ((n - 1) * q) (-d) (q * (-d) + (-d) ^ 2) B w) :
    let κ := (n + p - 2) / 2 * k
    let x := minimizer p (d * B) (κ * (1 + r))
    let m := sphere p (d * B) (κ * (1 + r)) x
    m ≤ r * (A' - κ) ∧ (r * (A' - κ) = m ↔ A = -κ ∧ w = x) := by
  dsimp only
  rw [hemisphere_identity hq hr hchange]
  obtain ⟨hle, he⟩ := (sphere_minimum (b := (n + p - 2) / 2 * k * (1 + r)) hp (mul_pos hd hB)).2.2
    w hw hw'
  constructor
  · linarith only [hle, hA]
  · constructor
    · intro h
      exact ⟨by linarith only [hle, h, hA], he.mp (by linarith only [hle, h, hA])⟩
    · rintro ⟨h, h'⟩
      linarith only [h, he.mpr h']

/-- Theorem 1.7(ii), coefficient estimate from the radial flux bound
B < n K coth(Kt). -/
theorem ball_coefficient {n p q d B : ℝ} (hn : 2 < n) (hp : 0 < p) (hp' : p ≤ 2)
    (hq : 0 < q) (hd : 0 < d) (hflux : B < n * q) :
    d * B * p / 2 < (n + p - 2) / 2 * (2 * q * d + d ^ 2) := by
  have h₁ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hflux hd) hp
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hn.le) (sub_nonneg.mpr hp'))
    (mul_pos hq hd).le
  have h₃ := mul_nonneg (show 0 ≤ n + p - 2 by linarith) (sq_nonneg d)
  linarith only [h₁, h₂, h₃]

/-- Exact reduction for the hyperbolic ball factor. Here d > 0 and
K²(ρ² - 1) = 2 q d + d² on 0 < t < T. -/
theorem ball_identity {n p q d B w k r A A' : ℝ}
    (hr : k * (r - 1) = 2 * q * d + d ^ 2)
    (hchange : r * A' - A = change n p ((n - 1) * q) d (q * d + d ^ 2) B w) :
    r * (A' + (n + p - 2) / 2 * k) - (A + (n + p - 2) / 2 * k) =
      ball p (d * B) ((n + p - 2) / 2 * (2 * q * d + d ^ 2)) w := by
  unfold change at hchange
  rw [space_form_radial] at hchange
  unfold ball
  linear_combination hchange + (n + p - 2) / 2 * hr

/-- Theorem 1.7(ii), comparison for regular points in the ball, including
the precise equality criterion on the squared slope. -/
theorem hyperbolic_ball_bound {n p q d B w k r A A' : ℝ}
    (hn : 2 < n) (hp : 0 < p) (hp' : p ≤ 2)
    (hq : 0 < q) (hd : 0 < d) (hB : 0 < B) (hflux : B < n * q)
    (hw : 0 < w) (hw' : w ≤ 1)
    (hr : k * (r - 1) = 2 * q * d + d ^ 2)
    (hchange : r * A' - A = change n p ((n - 1) * q) d (q * d + d ^ 2) B w) :
    let κ := (n + p - 2) / 2 * k
    A + κ ≤ r * (A' + κ) ∧ (r * (A' + κ) = A + κ ↔ w = 1) := by
  obtain ⟨h₁, h₂⟩ := ball_comparison hp hp' (mul_pos hd hB)
    (ball_coefficient hn hp hp' hq hd hflux) hw hw'
  rw [← ball_identity hr hchange] at h₁ h₂
  exact ⟨sub_nonneg.mp h₁, sub_eq_zero.symm.trans h₂⟩

/-! ## Radial monotonicity for complete conformal factors -/

/-- Mean value theorem on a compact interval inside the positive half-line. -/
private theorem positive_slope_witness {f g : ℝ → ℝ} {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (hd : ∀ x, 0 < x → HasDerivAt f (g x) x) :
    ∃ c ∈ Set.Ioo s t, g c = (f t - f s) / (t - s) :=
  exists_hasDerivAt_eq_slope f g hst
    (fun x hx => (hd x (hs.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (hs.trans hx.1))

/-- A primitive P of the conformal length element that diverges toward
the puncture forces a negative logarithmic derivative before each t. -/
theorem negative_derivative_before {P ω d : ℝ → ℝ} {t : ℝ}
    (hP : ∀ x, 0 < x → HasDerivAt P (Real.exp (ω x)) x)
    (hω : ∀ x, 0 < x → HasDerivAt ω (d x) x)
    (hdiv : ∀ M : ℝ, ∃ s, 0 < s ∧ s < t ∧ M < P t - P s) :
    ∃ x, 0 < x ∧ x < t ∧ d x < 0 := by
  obtain ⟨s, hs, hst, hslope⟩ := hdiv (t * Real.exp (ω t))
  obtain ⟨c, hc, he⟩ := positive_slope_witness hs hst (g := fun x => Real.exp (ω x)) hP
  have hc0 := hs.trans hc.1
  have hlt : ω t < ω c := by
    rw [← Real.exp_lt_exp, he, lt_div_iff₀ (sub_pos.mpr hst)]
    linarith only [hslope, mul_pos hs (Real.exp_pos (ω t))]
  obtain ⟨x, hx, hdx⟩ := positive_slope_witness hc0 hc.2 hω
  refine ⟨x, hc0.trans hx.1, hx.2, ?_⟩
  rw [hdx]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hc.2)

/-- The weight H is S_K raised to (n-1)/(p-1). Only its logarithmic
derivative enters the integrating factor identity. -/
theorem weighted_derivative {n p : ℝ} (hp : 1 < p)
    {H ω d : ℝ → ℝ} {x h dd : ℝ}
    (hH : HasDerivAt H (h / (p - 1) * H x) x)
    (hω : HasDerivAt ω (d x) x) (hd : HasDerivAt d dd x) :
    let l := (n - p) / (2 * (p - 1))
    HasDerivAt (fun y => H y * Real.exp (l * ω y) * d y)
      (H x * Real.exp (l * ω x) / (p - 1) * radial n p h (d x) dd) x := by
  let l := (n - p) / (2 * (p - 1))
  have hw := (hH.mul (hω.const_mul l).exp).mul hd
  have hp' : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  dsimp only
  convert hw using 1
  unfold radial
  dsimp only [l, Pi.mul_apply]
  field_simp
  ring

/-- Theorem 1.6, strict negativity of the logarithmic derivative at every
positive radius, deduced from the radial differential inequality and the
divergence of the length primitive at zero. -/
theorem complete_factor_decreases {n p : ℝ} (hp : 1 < p)
    {P ω d dd H h : ℝ → ℝ}
    (hP : ∀ x, 0 < x → HasDerivAt P (Real.exp (ω x)) x)
    (hω : ∀ x, 0 < x → HasDerivAt ω (d x) x)
    (hd : ∀ x, 0 < x → HasDerivAt d (dd x) x)
    (hH : ∀ x, 0 < x → HasDerivAt H (h x / (p - 1) * H x) x)
    (hpos : ∀ x, 0 < x → 0 < H x)
    (hr : ∀ x, 0 < x → radial n p (h x) (d x) (dd x) ≤ 0)
    (hdiv : ∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < P 1 - P s)
    {t : ℝ} (ht : 0 < t) : d t < 0 := by
  have htail : ∀ M : ℝ, ∃ s, 0 < s ∧ s < t ∧ M < P t - P s := by
    intro M
    obtain ⟨s, hs, hs1, hbig⟩ := hdiv (P 1 - P t + max M 0)
    refine ⟨s, hs, ?_, by linarith only [hbig, le_max_left M 0]⟩
    by_contra hnot
    have ht' := le_of_not_gt hnot
    rcases ht'.eq_or_lt with he | he
    · subst s
      linarith only [hbig, le_max_right M 0]
    obtain ⟨x, _, hx⟩ := positive_slope_witness ht he (g := fun x => Real.exp (ω x)) hP
    have hgt := (eq_div_iff (sub_pos.mpr he).ne').mp hx
    linarith only [hgt, mul_pos (Real.exp_pos (ω x)) (sub_pos.mpr he), hbig, le_max_right M 0]
  obtain ⟨s, hs, hst, hneg⟩ := negative_derivative_before hP hω htail
  let l := (n - p) / (2 * (p - 1))
  let F := fun x => H x * Real.exp (l * ω x) * d x
  let D := fun x => H x * Real.exp (l * ω x) / (p - 1) * radial n p (h x) (d x) (dd x)
  have hF : ∀ x, 0 < x → HasDerivAt F (D x) x :=
    fun x hx => weighted_derivative hp (hH x hx) (hω x hx) (hd x hx)
  obtain ⟨c, hc, he⟩ := positive_slope_witness hs hst hF
  have hc0 := hs.trans hc.1
  have hD : D c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (mul_pos (hpos c hc0) (Real.exp_pos _)).le (sub_pos.mpr hp).le) (hr c hc0)
  have hdec : F t ≤ F s := by
    rw [he, div_le_iff₀ (sub_pos.mpr hst)] at hD
    linarith only [hD]
  have hsneg : F s < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (hpos s hs) (Real.exp_pos _)) hneg
  exact neg_of_mul_neg_right (hdec.trans_lt hsneg) (mul_pos (hpos t ht) (Real.exp_pos _)).le

/-- The logarithmic variable at p = n and its exponential transform at
p ≠ n, normalized to have the same derivative formula. -/
def transformed (l : ℝ) (ω : ℝ → ℝ) (x : ℝ) :=
  if l = 0 then ω x else Real.exp (l * ω x) / l

theorem transformed_derivative (l : ℝ) {ω : ℝ → ℝ} {x d : ℝ}
    (hω : HasDerivAt ω d x) :
    HasDerivAt (transformed l ω) (Real.exp (l * ω x) * d) x := by
  unfold transformed
  by_cases hl : l = 0
  · subst l
    simpa using hω
  simp only [ite_eq_right hl]
  convert (hω.const_mul l).exp.div_const l using 1
  field_simp

private theorem constant_of_zero_derivative {f : ℝ → ℝ}
    (h : ∀ x, 0 < x → HasDerivAt f 0 x) {x : ℝ} (hx : 0 < x) :
    f x = f 1 := by
  rcases lt_trichotomy x 1 with hlt | he | hgt
  · obtain ⟨_, _, hz⟩ := positive_slope_witness (g := fun _ => 0) hx hlt h
    have hz' := (eq_div_iff (sub_pos.mpr hlt).ne').mp hz
    linarith
  · rw [he]
  · obtain ⟨_, _, hz⟩ := positive_slope_witness (g := fun _ => 0) zero_lt_one hgt h
    have hz' := (eq_div_iff (sub_pos.mpr hgt).ne').mp hz
    linarith

/-- The equality ODE in Theorem 1.6. On the positive half-line the
transformed logarithm is affine in the radial Green variable exactly when
the radial normal curvature defect vanishes. Endpoint integrability and
the admissible affine constants are separate questions. -/
theorem radial_zero_iff_affine {n p : ℝ} (hp : 1 < p)
    {G ω d dd H h : ℝ → ℝ}
    (hG : ∀ x, 0 < x → HasDerivAt G (-(H x)⁻¹) x)
    (hω : ∀ x, 0 < x → HasDerivAt ω (d x) x)
    (hd : ∀ x, 0 < x → HasDerivAt d (dd x) x)
    (hH : ∀ x, 0 < x → HasDerivAt H (h x / (p - 1) * H x) x)
    (hpos : ∀ x, 0 < x → 0 < H x) :
    (∀ x, 0 < x → radial n p (h x) (d x) (dd x) = 0) ↔
    ∃ a b : ℝ, ∀ x, 0 < x →
      transformed ((n - p) / (2 * (p - 1))) ω x = a + b * G x := by
  let l := (n - p) / (2 * (p - 1))
  let V := transformed l ω
  let F := fun x => H x * Real.exp (l * ω x) * d x
  have hF : ∀ x, 0 < x → HasDerivAt F
      (H x * Real.exp (l * ω x) / (p - 1) * radial n p (h x) (d x) (dd x)) x :=
    fun x hx => weighted_derivative hp (hH x hx) (hω x hx) (hd x hx)
  have hV : ∀ x, 0 < x → HasDerivAt V (Real.exp (l * ω x) * d x) x :=
    fun x hx => transformed_derivative l (hω x hx)
  constructor
  · intro hz
    have hconst : ∀ x, 0 < x → HasDerivAt F 0 x := by
      intro x hx
      simpa only [hz x hx, mul_zero] using hF x hx
    have hsum : ∀ x, 0 < x → HasDerivAt (fun y => V y + F 1 * G y) 0 x := by
      intro x hx
      have h1 := constant_of_zero_derivative hconst hx
      have h0 := (hpos x hx).ne'
      convert (hV x hx).add ((hG x hx).const_mul (F 1)) using 1
      rw [← h1]
      dsimp only [F]
      field_simp
      ring
    refine ⟨V 1 + F 1 * G 1, -F 1, ?_⟩
    intro x hx
    change V x = _
    have h1 : V x + F 1 * G x = V 1 + F 1 * G 1 := constant_of_zero_derivative hsum hx
    linarith only [h1]
  · rintro ⟨a, b, hline⟩
    have hconst : ∀ x, 0 < x → F x = -b := by
      intro x hx
      have he : Filter.EventuallyEq (nhds x) V (fun y => a + b * G y) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) (fun y hy => hline y hy)
      have h1 := (hV x hx).unique
        ((((hG x hx).const_mul b).const_add a).congr_of_eventuallyEq he)
      have h0 := (hpos x hx).ne'
      change H x * Real.exp (l * ω x) * d x = _
      rw [mul_assoc, h1]
      field_simp
    intro x hx
    have he : Filter.EventuallyEq (nhds x) F (fun _ => -b) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) (fun y hy => hconst y hy)
    have hzero := (hF x hx).unique ((hasDerivAt_const x (-b)).congr_of_eventuallyEq he)
    exact (mul_eq_zero.mp hzero).resolve_left
      (div_pos (mul_pos (hpos x hx) (Real.exp_pos _)) (sub_pos.mpr hp)).ne'

/-! ## Optimality under the attainable-slope hypothesis

At one prescribed height, X indexes regular points across the comparison
class, w gives their squared slopes, and E is the Ricci contribution to the
normal curvature. The hypothesis "realize" is the pointwise consequence of
the radial shooting lemma. All the model points in this lemma have E = 0.
-/

/-- The spherical lower envelope is attained, and a uniform lower bound by
the target space form is equivalent to the sharp coefficient test. -/
theorem attained_hemisphere_bound {X : Type*} {p a b : ℝ} (hp : 2 < p) (ha : 0 < a)
    (w E : X → ℝ) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (hE : ∀ x, 0 ≤ E x)
    (realize : ∀ y : ℝ, 0 < y → y ≤ 1 → ∃ x, w x = y ∧ E x = 0) :
    IsLeast (Set.range (fun x => E x + sphere p a b (w x)))
      (sphere p a b (minimizer p a b)) ∧
    ((∀ x, 0 ≤ E x + sphere p a b (w x)) ↔ 2 * b ≤ p * a) := by
  obtain ⟨hm, hm', hmin⟩ := sphere_minimum (b := b) hp ha
  constructor
  · constructor
    · obtain ⟨x, hx, hz⟩ := realize _ hm hm'
      exact ⟨x, by simp only [hx, hz, zero_add]⟩
    · rintro _ ⟨x, rfl⟩
      exact (hmin (w x) (hw x).1 (hw x).2).1.trans (le_add_of_nonneg_left (hE x))
  · rw [← sphere_threshold hp ha]
    constructor
    · intro he y hy hy'
      obtain ⟨x, hx, hz⟩ := realize y hy hy'
      simpa only [hx, hz, zero_add] using he x
    · intro he x
      exact add_nonneg (hE x) (he _ (hw x).1 (hw x).2)

/-- For the ball factor with p > 2 no finite lower bound survives on a class
realizing all regular slopes with zero Ricci excess. -/
theorem attained_ball_unbounded {X : Type*} {p a b : ℝ} (hp : 2 < p) (ha : 0 < a)
    (w E : X → ℝ) (realize : ∀ y : ℝ, 0 < y → y ≤ 1 → ∃ x, w x = y ∧ E x = 0) :
    ¬ BddBelow (Set.range (fun x => E x + ball p a b (w x))) := by
  rintro ⟨L, hL⟩
  obtain ⟨y, hy, hy', _, hlt⟩ := ball_unbounded (b := b) hp ha L zero_lt_one
  obtain ⟨x, hx, hz⟩ := realize y hy hy'.le
  have h := hL (Set.mem_range_self (f := fun x => E x + ball p a b (w x)) x)
  exact (not_le.mpr hlt) (by simpa only [hx, hz, zero_add] using h)

/-! ## Completeness for a length metric -/

/-- The metric argument of Theorem 1.6. The map i embeds the conformal
domain X into its complete ambient space Y. The hypotheses on P express
monotonicity and divergence of the primitive at the two ends. The geometric
inputs are control of P by the length distance and control of ambient
distances on short paths in compact height strips. -/
theorem complete_length_metric {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (i : X → Y) (v : Y → ℝ) (P : ℝ → ℝ) (hi : Topology.IsInducing i)
    (hv : Continuous v) (hdom : ∀ y, y ∈ Set.range i ↔ 0 < v y)
    (hmono : MonotoneOn P (Set.Ioi 0))
    (hlo : ∀ M : ℝ, ∃ s, 0 < s ∧ P s < M) (hup : ∀ M : ℝ, ∃ s, 0 < s ∧ M < P s)
    (hP : ∀ x y, |P (v (i x)) - P (v (i y))| ≤ dist x y)
    (hshort : ∀ a b : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∀ x y : X,
      a ≤ v (i x) → v (i x) ≤ b → dist x y < 1 → dist (i x) (i y) ≤ C * dist x y) :
    CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨R, _, hR⟩ := cauchySeq_bdd hu
  obtain ⟨a, ha, hlow⟩ := hlo (P (v (i (u 0))) - R)
  obtain ⟨b, hb, hhigh⟩ := hup (P (v (i (u 0))) + R)
  have hstrip : ∀ j, a ≤ v (i (u j)) ∧ v (i (u j)) ≤ b := by
    intro j
    have hj := (hdom (i (u j))).mp ⟨u j, rfl⟩
    obtain ⟨h₁, h₂⟩ := abs_lt.mp ((hP (u j) (u 0)).trans_lt (hR j 0))
    constructor
    · by_contra hn
      have h := hmono hj ha (le_of_not_ge hn)
      linarith only [hlow, h₁, h]
    · by_contra hn
      have h := hmono hb hj (le_of_not_ge hn)
      linarith only [hhigh, h₂, h]
  obtain ⟨C, hC, hdist⟩ := hshort a b ha
  have hc : CauchySeq (i ∘ u) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (min 1 (ε / C))
      (lt_min zero_lt_one (div_pos hε hC))
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (hN m hm n hn)
    exact (hdist (u m) (u n) (hstrip m).1 (hstrip m).2 h₁).trans_lt
      ((lt_div_iff₀' hC).mp h₂)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  have hclosed : a ≤ v y := ge_of_tendsto' ((hv.tendsto y).comp hy) (fun j => (hstrip j).1)
  obtain ⟨x, rfl⟩ := (hdom y).mpr (ha.trans_le hclosed)
  exact ⟨x, hi.tendsto_nhds_iff.mpr hy⟩

end PLaplace.Conformal

end
