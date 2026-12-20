module
public import Mathlib.Analysis.Calculus.Deriv.Pow

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# The one-variable argument in Theorem 1.2

We write `m` for the critical Sobolev exponent. Only its relation to `p`
is needed here. The primitive is specified by the fundamental theorem
of calculus on the positive half-line and its value at zero.

The two directions below concern the growth of the nonlinearity. Passing
from a growth bound to an estimate on a manifold, or from a concentrating
source to a solution of the radial equation, requires additional PDE or ODE
arguments.
-/

namespace PLaplace.Scale

open Set Filter
open scoped Topology

/-- One strict dilation, uniformly in the initial height. -/
def DilationGap (J : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ τ θ : ℝ, 1 < τ ∧ 0 < θ ∧ θ < 1 ∧
    ∀ s : ℝ, 0 < s → J (τ * s) ≤ θ * τ ^ m * J s

/-- The normalized source in the paper. -/
noncomputable def H (f : ℝ → ℝ) (p s : ℝ) : ℝ := f s / s ^ (p - 1)

variable {J f : ℝ → ℝ} {p m τ θ : ℝ}

/-- The hypotheses on the primitive used in this file. -/
structure Primitive (J f : ℝ → ℝ) (m : ℝ) : Prop where
  at_zero : J 0 = 0
  cont : ContinuousOn J (Ici 0)
  deriv : ∀ s : ℝ, 0 < s → HasDerivAt J (f s) s
  pos : ∀ s : ℝ, 0 < s → 0 < f s
  mono : MonotoneOn f (Ioi 0)
  pohozaev : ∀ s : ℝ, 0 < s → s * f s ≤ m * J s

theorem Primitive.strictMono (h : Primitive J f m) : StrictMonoOn J (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) h.cont
  intro x hx
  rw [interior_Ici] at hx
  rw [(h.deriv x hx).deriv]
  exact h.pos x hx

theorem Primitive.positive (h : Primitive J f m) {s : ℝ} (hs : 0 < s) : 0 < J s := by
  have hp : J 0 < J s := h.strictMono le_rfl hs.le hs
  rwa [h.at_zero] at hp

/-- Monotonicity of the source bounds the primitive by its endpoint rectangle. -/
theorem Primitive.rectangle (h : Primitive J f m) {s : ℝ} (hs : 0 < s) :
    J s ≤ s * f s := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope J f hs
    (h.cont.mono Icc_subset_Ici_self) (fun t ht => h.deriv t ht.1)
  rw [h.at_zero, sub_zero, sub_zero] at he
  rw [mul_comm, ← div_le_iff₀ hs, ← he]
  exact h.mono hc.1 hs hc.2.le

/-- The Pohozaev sign hypothesis makes the normalized primitive antitone. -/
theorem Primitive.normalized (h : Primitive J f m) :
    AntitoneOn (fun s : ℝ => J s / s ^ m) (Ioi 0) := by
  have hder (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun x : ℝ => J x / x ^ m)
        ((f s * s ^ m - J s * (m * s ^ (m - 1))) / (s ^ m) ^ 2) s :=
    (h.deriv s hs).div (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))
      (Real.rpow_pos_of_pos hs m).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hp : 0 < x := interior_subset hx
    rw [(hder x hp).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply sub_nonpos.mpr
    calc
      f x * x ^ m = (x * f x) * x ^ (m - 1) := by
        rw [Real.rpow_sub_one hp.ne']
        field_simp

      _ ≤ (m * J x) * x ^ (m - 1) :=
        mul_le_mul_of_nonneg_right (h.pohozaev x hp) (Real.rpow_nonneg hp.le _)
      _ = _ := by ring

/-- Select an exponent strictly between the two orders while preserving the step bound. -/
theorem exponent_between (hp : p < m) (hτ : 1 < τ) (hθ : θ < 1) :
    ∃ q : ℝ, p < q ∧ q < m ∧ θ * τ ^ m ≤ τ ^ q := by
  have hτp : 0 < τ := zero_lt_one.trans hτ
  have hmax : max (τ ^ p) (θ * τ ^ m) < τ ^ m :=
    max_lt (Real.rpow_lt_rpow_of_exponent_lt hτ hp)
      (mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hτp _) hθ)
  obtain ⟨w, hw, hw'⟩ := exists_between hmax
  have hwpos : 0 < w :=
    (Real.rpow_pos_of_pos hτp p).trans ((le_max_left _ _).trans_lt hw)
  let q := Real.log w / Real.log τ
  have he : τ ^ q = w := by
    rw [Real.rpow_def_of_pos hτp, show Real.log τ * q = Real.log w from
      mul_div_cancel₀ _ (Real.log_pos hτ).ne', Real.exp_log hwpos]
  refine ⟨q, (Real.rpow_lt_rpow_left_iff hτ).mp ?_,
    (Real.rpow_lt_rpow_left_iff hτ).mp ?_, ?_⟩
  · rw [he]
    exact (le_max_left _ _).trans_lt hw
  · rwa [he]
  · rw [he]
    exact (le_max_right _ _).trans hw.le

/-- Iterate a bound at one scale and bracket the arbitrary ratio by consecutive powers. -/
theorem all_scales {q : ℝ} (hτ : 1 < τ) (hq : 0 < q)
    (hmono : MonotoneOn J (Ici 0)) (hpos : ∀ s : ℝ, 0 < s → 0 < J s)
    (hstep : ∀ s : ℝ, 0 < s → J (τ * s) ≤ τ ^ q * J s)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    J t ≤ τ ^ q * (t / s) ^ q * J s := by
  have hτp := zero_lt_one.trans hτ
  have hiter (n : ℕ) : J (τ ^ n * s) ≤ (τ ^ n) ^ q * J s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, Real.mul_rpow hτp.le (pow_nonneg hτp.le n), mul_assoc]
      exact (hstep _ (mul_pos (pow_pos hτp n) hs)).trans
        (mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg hτp.le _))
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hs).mpr hst) hτ
  have ht : 0 < t := hs.trans_le hst
  have htn : t ≤ τ ^ (n + 1) * s := ((div_lt_iff₀ hs).mp hn').le
  calc
    J t ≤ J (τ ^ (n + 1) * s) := hmono ht.le (ht.le.trans htn) htn
    _ ≤ _ := hiter (n + 1)
    _ ≤ τ ^ q * (t / s) ^ q * J s := by
      rw [pow_succ', Real.mul_rpow hτp.le (pow_nonneg hτp.le n)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pow_nonneg hτp.le n) hn hq.le)
          (Real.rpow_nonneg hτp.le _)) (hpos s hs).le

/-- Theorem 1.2, step (iv) to the growth hypotheses in Theorem 1.1. -/
theorem growth_of_gap (h : Primitive J f m) (hp : 0 < p) (hpm : p < m)
    (hgap : DilationGap J m) :
    ∃ β A : ℝ, 0 < β ∧ β < m - p ∧ 1 ≤ A ∧
      ∀ s t : ℝ, 0 < s → s ≤ t → H f p t / H f p s ≤ A * (t / s) ^ β := by
  obtain ⟨τ, θ, hτ, _, hθ, hstep⟩ := hgap
  obtain ⟨q, hpq, hqm, hq⟩ := exponent_between hpm hτ hθ
  have hstep' (x : ℝ) (hx : 0 < x) : J (τ * x) ≤ τ ^ q * J x :=
    (hstep x hx).trans (mul_le_mul_of_nonneg_right hq (h.positive hx).le)
  have hm : 0 < m := hp.trans hpm
  have htq := Real.rpow_pos_of_pos (zero_lt_one.trans hτ) q
  refine ⟨q - p, max 1 (m * τ ^ q), sub_pos.mpr hpq, sub_lt_sub_right hqm _,
    le_max_left _ _, ?_⟩
  intro s t hs hst
  have ht := hs.trans_le hst
  have hr := div_pos ht hs
  have hJ := all_scales hτ (hp.trans hpq) h.strictMono.monotoneOn
    (fun _ hx => h.positive hx) hstep' hs hst
  have hst' : t * f t ≤ (m * τ ^ q) * (t / s) ^ q * (s * f s) := by
    calc
      t * f t ≤ m * J t := h.pohozaev _ ht
      _ ≤ m * (τ ^ q * (t / s) ^ q * (s * f s)) :=
        mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_left (h.rectangle hs)
          (mul_nonneg htq.le (Real.rpow_nonneg hr.le _)))) hm.le
      _ = _ := by ring
  have hsp := Real.rpow_pos_of_pos hs p
  have htp := Real.rpow_pos_of_pos ht p
  have hfs := h.pos s hs
  calc
    H f p t / H f p s = (t * f t) / (t ^ p) / (s * f s / s ^ p) := by
      unfold H
      rw [Real.rpow_sub_one ht.ne', Real.rpow_sub_one hs.ne']
      field_simp

    _ ≤ ((m * τ ^ q) * (t / s) ^ q * (s * f s)) / (t ^ p) / (s * f s / s ^ p) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hst' htp.le)
        (div_nonneg (mul_nonneg hs.le hfs.le) hsp.le)
    _ = (m * τ ^ q) * (t / s) ^ (q - p) := by
      rw [Real.rpow_sub hr, Real.div_rpow ht.le hs.le p]
      field_simp

    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)

/-- Failure of a uniform gap forces a near-critical power law on every
prescribed multiplicative window. The same height works throughout the window. -/
theorem critical_window (h : Primitive J f m) (hgap : ¬ DilationGap J m)
    {R : ℝ} (hR : 1 < R) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, R⁻¹ ≤ t → t ≤ R →
      θ * t ^ m ≤ J (b * t) / J b ∧ J (b * t) / J b ≤ t ^ m / θ := by
  have hR0 := zero_lt_one.trans hR
  have hR2 := one_lt_mul_of_lt_of_le hR hR.le
  have hex : ∃ s : ℝ, 0 < s ∧ θ * (R * R) ^ m * J s < J (R * R * s) := by
    by_contra hn
    refine hgap ⟨R * R, θ, hR2, hθ, hθ', fun s hs => le_of_not_gt ?_⟩
    exact fun hlt => hn ⟨s, hs, hlt⟩
  obtain ⟨s, hs, hclose⟩ := hex
  let b := R * s
  have hb : 0 < b := mul_pos hR0 hs
  have hsb : s ≤ b := le_mul_of_one_le_left hs.le hR.le
  have hbu : b ≤ R * b := le_mul_of_one_le_left hb.le hR.le
  let D := fun x : ℝ => J x / x ^ m
  have hclose' : θ * D s ≤ D (R * b) := by
    dsimp [D, b]
    rw [← mul_assoc, Real.mul_rpow (mul_pos hR0 hR0).le hs.le]
    rw [le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (mul_pos hR0 hR0) m)
      (Real.rpow_pos_of_pos hs m))]
    convert hclose.le using 1
    have hsm := Real.rpow_pos_of_pos hs m
    field_simp

  refine ⟨b, hb, ?_⟩
  intro t hlt htu
  have ht := (inv_pos.mpr hR0).trans_le hlt
  have hst : s ≤ b * t := by
    calc
      s = b * R⁻¹ := by dsimp [b]; field_simp
      _ ≤ b * t := mul_le_mul_of_nonneg_left hlt hb.le
  have htu' : b * t ≤ R * b := by
    rw [mul_comm R]
    exact mul_le_mul_of_nonneg_left htu hb.le
  have hbtu := mul_pos hb ht
  have hu := mul_pos hR0 hb
  have hlow : θ * D b ≤ D (b * t) :=
    (mul_le_mul_of_nonneg_left (h.normalized hs hb hsb) hθ.le).trans
      (hclose'.trans (h.normalized hbtu hu htu'))
  have hhigh : θ * D (b * t) ≤ D b :=
    (mul_le_mul_of_nonneg_left (h.normalized hs hbtu hst) hθ.le).trans
      (hclose'.trans (h.normalized hb hu hbu))
  have hbm := Real.rpow_pos_of_pos hb m
  have htm := Real.rpow_pos_of_pos ht m
  have hJb := h.positive hb
  dsimp [D] at hlow hhigh
  rw [Real.mul_rpow hb.le ht.le] at hlow hhigh
  constructor
  · rw [← mul_div_assoc, mul_comm (b ^ m), ← div_div, div_le_div_iff_of_pos_right hbm,
      le_div_iff₀ htm] at hlow
    rw [le_div_iff₀ hJb]
    linarith only [hlow]
  · rw [← mul_div_assoc, mul_comm (b ^ m), ← div_div, div_le_div_iff_of_pos_right hbm,
      div_le_iff₀ htm] at hhigh
    rw [div_le_div_iff₀ hJb hθ]
    linarith only [hhigh]

/-- By exhausting the positive axis one obtains a single sequence of heights. -/
theorem critical_primitive (h : Primitive J f m) (hgap : ¬ DilationGap J m) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ ∀ t : ℝ, 0 < t →
      Tendsto (fun n => J (b n * t) / J (b n)) atTop (𝓝 (t ^ m)) := by
  have hselect (R : ℝ) : ∃ b : ℝ, 0 < b ∧ (1 < R →
      ∀ t : ℝ, R⁻¹ ≤ t → t ≤ R →
      (1 - R⁻¹) * t ^ m ≤ J (b * t) / J b ∧ J (b * t) / J b ≤ t ^ m / (1 - R⁻¹)) := by
    by_cases hR : 1 < R
    · obtain ⟨b, hb, hw⟩ := critical_window h hgap hR
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ hR))
        (sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans hR)))
      exact ⟨b, hb, fun _ => hw⟩
    · exact ⟨1, one_pos, fun h' => (hR h').elim⟩
  choose b hb hw using hselect
  refine ⟨fun n => b n, fun n => hb n, ?_⟩
  intro t ht
  have hθ : Tendsto (fun R : ℝ => 1 - R⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hwin : ∀ᶠ R : ℝ in atTop,
      (1 - R⁻¹) * t ^ m ≤ J (b R * t) / J (b R) ∧ J (b R * t) / J (b R) ≤ t ^ m / (1 - R⁻¹) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop t,
      tendsto_inv_atTop_zero.eventually (gt_mem_nhds ht)] with R hR hRt hti
    exact hw R hR t hti.le hRt
  have hl : Tendsto (fun R : ℝ => (1 - R⁻¹) * t ^ m) atTop (𝓝 (t ^ m)) := by
    simpa only [one_mul] using hθ.mul_const (t ^ m)
  have hu : Tendsto (fun R : ℝ => t ^ m / (1 - R⁻¹)) atTop (𝓝 (t ^ m)) := by
    simpa only [div_one] using! (tendsto_const_nhds (x := t ^ m)).div hθ one_ne_zero
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hwin.mono fun _ hR => hR.1) (hwin.mono fun _ hR => hR.2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Squeeze the derivative between two secant slopes. The approximating
functions need only have nondecreasing derivatives on the positive axis. -/
theorem convex_derivative_limit {G D : ℕ → ℝ → ℝ}
    (hder : ∀ n x, 0 < x → HasDerivAt (G n) (D n x) x)
    (hmono : ∀ n, MonotoneOn (D n) (Ioi 0))
    (hlim : ∀ x : ℝ, 0 < x → Tendsto (fun n => G n x) atTop (𝓝 (x ^ m)))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => D n t) atTop (𝓝 (m * t ^ (m - 1))) := by
  let P := fun x : ℝ => x ^ m
  have hsec (n : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
      D n x ≤ slope (G n) x y ∧ slope (G n) x y ≤ D n y := by
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (G n) (D n) hxy
      (fun z hz => (hder n z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hder n z (hx.trans hz.1))
    rw [slope_def_field, ← he]
    exact ⟨hmono n hx (hx.trans hc.1) hc.1.le,
      hmono n (hx.trans hc.1) (hx.trans hxy) hc.2.le⟩
  have hnear : Tendsto (slope P t) (𝓝[≠] t) (𝓝 (m * t ^ (m - 1))) :=
    hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_rpow_const (Or.inl ht.ne'))
  have hseq {x : ℝ} (hx : 0 < x) :
      Tendsto (fun n => slope (G n) t x) atTop (𝓝 (slope P t x)) := by
    simp only [slope_def_field, P]
    exact ((hlim x hx).sub (hlim t ht)).div_const _
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hleft : ∀ᶠ x in 𝓝[<] t, 0 < x ∧ x < t ∧ a < slope P t x :=
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht)).and
        ((eventually_mem_nhdsWithin).and
          ((hnear.mono_left (nhdsLT_le_nhdsNE t)).eventually (lt_mem_nhds ha)))
    obtain ⟨x, hx, hxt, hax⟩ := hleft.exists
    filter_upwards [(hseq hx).eventually (lt_mem_nhds hax)] with n hn
    rw [slope_comm] at hn
    exact hn.trans_le (hsec n hx hxt).2
  · intro a ha
    have hright : ∀ᶠ x in 𝓝[>] t, t < x ∧ slope P t x < a :=
      eventually_mem_nhdsWithin.and
        ((hnear.mono_left (nhdsGT_le_nhdsNE t)).eventually (gt_mem_nhds ha))
    obtain ⟨x, htx, hxa⟩ := hright.exists
    filter_upwards [(hseq (ht.trans htx)).eventually (gt_mem_nhds hxa)] with n hn
    exact (hsec n ht htx).1.trans_lt hn

/-- The source concentrates on the critical power when the dilation gap fails.
This statement is pointwise in the rescaled height. -/
theorem critical_source (h : Primitive J f m) (hm : 0 < m)
    (hgap : ¬ DilationGap J m) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ ∀ t : ℝ, 0 < t →
      Tendsto (fun n => f (b n * t) / f (b n)) atTop (𝓝 (t ^ (m - 1))) := by
  obtain ⟨b, hb, hlim⟩ := critical_primitive h hgap
  let G := fun (n : ℕ) (x : ℝ) => J (b n * x) / J (b n)
  let D := fun (n : ℕ) (x : ℝ) => f (b n * x) * b n / J (b n)
  have hder (n : ℕ) (x : ℝ) (hx : 0 < x) : HasDerivAt (G n) (D n x) x := by
    have hlin : HasDerivAt (fun y : ℝ => b n * y) (b n) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (b n)
    exact ((h.deriv _ (mul_pos (hb n) hx)).comp x hlin).div_const _
  have hmono (n : ℕ) : MonotoneOn (D n) (Ioi 0) := by
    intro x hx y hy hxy
    have hf := h.mono (mul_pos (hb n) hx) (mul_pos (hb n) hy)
      (mul_le_mul_of_nonneg_left hxy (hb n).le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf (hb n).le)
      (h.positive (hb n)).le
  have hD (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => D n x) atTop (𝓝 (m * x ^ (m - 1))) :=
    convex_derivative_limit hder hmono hlim hx
  refine ⟨b, hb, fun t ht => ?_⟩
  have hD1 : Tendsto (fun n => D n 1) atTop (𝓝 m) := by
    simpa only [Real.one_rpow, mul_one] using hD 1 one_pos
  have eqn (n : ℕ) : D n t / D n 1 = f (b n * t) / f (b n) := by
    dsimp [D]
    rw [mul_one]
    have hp := hb n
    have hJ := h.positive hp
    have hf := h.pos _ hp
    field_simp

  have hquot : Tendsto (fun n => D n t / D n 1) atTop (𝓝 (m * t ^ (m - 1) / m)) :=
    (hD t ht).div hD1 hm.ne'
  simpa only [eqn, mul_div_cancel_left₀ _ hm.ne'] using hquot

/-- Pointwise convergence of increasing functions to a continuous limit
improves to locally uniform convergence on the positive axis. -/
theorem monotone_locally_uniform {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hmono : ∀ n, MonotoneOn (G n) (Ioi 0))
    (hlim : ∀ x : ℝ, 0 < x → Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    (hcont : ∀ x : ℝ, 0 < x → ContinuousAt g x) :
    TendstoLocallyUniformlyOn G g atTop (Ioi 0) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hδ : 0 < ε / 3 := by linarith
  let U := {y : ℝ | 0 < y ∧ dist (g y) (g x) < ε / 3}
  have hU : U ∈ 𝓝 x :=
    inter_mem (Ioi_mem_nhds hx) ((hcont x hx).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ))
  have hleft : ∀ᶠ y in 𝓝[<] x, y ∈ U ∧ y < x :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_mem_set.mpr hU)).and
      eventually_mem_nhdsWithin
  have hright : ∀ᶠ y in 𝓝[>] x, y ∈ U ∧ x < y :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_mem_set.mpr hU)).and
      eventually_mem_nhdsWithin
  obtain ⟨a, ⟨ha, hag⟩, hax⟩ := hleft.exists
  obtain ⟨b, ⟨hb, hbg⟩, hxb⟩ := hright.exists
  refine ⟨U ∩ Ioo a b, mem_nhdsWithin_of_mem_nhds (inter_mem hU (Ioo_mem_nhds hax hxb)), ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp (hlim a ha)) _ hδ,
    (Metric.tendsto_nhds.mp (hlim b hb)) _ hδ] with n hna hnb
  rintro y ⟨⟨hy, hyg⟩, hay, hyb⟩
  have hlow := hmono n ha hy hay.le
  have hhigh := hmono n hy hb hyb.le
  rw [Real.dist_eq, abs_lt] at hag hbg hyg hna hnb ⊢
  constructor <;> linarith

/-- The dilation sequence in the necessity argument converges uniformly
on compact subintervals of the positive half-line. -/
theorem critical_source_locally_uniform (h : Primitive J f m) (hm : 0 < m)
    (hgap : ¬ DilationGap J m) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧
      TendstoLocallyUniformlyOn (fun n t => f (b n * t) / f (b n))
        (fun t : ℝ => t ^ (m - 1)) atTop (Ioi 0) := by
  obtain ⟨b, hb, hlim⟩ := critical_source h hm hgap
  refine ⟨b, hb, monotone_locally_uniform ?_ hlim ?_⟩
  · intro n x hx y hy hxy
    exact div_le_div_of_nonneg_right
      (h.mono (mul_pos (hb n) hx) (mul_pos (hb n) hy)
        (mul_le_mul_of_nonneg_left hxy (hb n).le)) (h.pos _ (hb n)).le
  · exact fun t ht => Real.continuousAt_rpow_const t _ (.inl ht.ne')

/-- A critical tangent to the source rules out every strictly subcritical
power bound, regardless of the constant in that bound. -/
theorem critical_excludes_growth
    (hconc : ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ ∀ t : ℝ, 0 < t →
      Tendsto (fun n => f (b n * t) / f (b n)) atTop (𝓝 (t ^ (m - 1)))) :
    ¬ ∃ β A : ℝ, 0 < β ∧ β < m - p ∧ 1 ≤ A ∧
      ∀ s t : ℝ, 0 < s → s ≤ t → H f p t / H f p s ≤ A * (t / s) ^ β := by
  obtain ⟨b, hb, hl⟩ := hconc
  rintro ⟨β, A, _, hβ, hA, hg⟩
  let γ := m - p - β
  have hγ : 0 < γ := sub_pos.mpr hβ
  have hA' : 1 < A + 1 := lt_add_of_pos_left _ (zero_lt_one.trans_le hA)
  let t := (A + 1) ^ γ⁻¹
  have ht1 : 1 < t := Real.one_lt_rpow hA' (inv_pos.mpr hγ)
  have ht := zero_lt_one.trans ht1
  have hbound (n : ℕ) : f (b n * t) / f (b n) / t ^ (p - 1) ≤ A * t ^ β := by
    have hh := hg (b n) (b n * t) (hb n) (le_mul_of_one_le_right (hb n).le ht1.le)
    rw [mul_div_cancel_left₀ _ (hb n).ne'] at hh
    convert hh using 1
    unfold H
    rw [Real.mul_rpow (hb n).le ht.le]
    have hbpow := Real.rpow_pos_of_pos (hb n) (p - 1)
    rw [div_div_div_comm, mul_div_cancel_left₀ _ hbpow.ne']
  have hlim := le_of_tendsto ((hl t ht).div_const (t ^ (p - 1))) (Eventually.of_forall hbound)
  rw [← Real.rpow_sub ht, show m - 1 - (p - 1) = γ + β by dsimp [γ]; ring,
    Real.rpow_add ht] at hlim
  have hpow : t ^ γ = A + 1 := Real.rpow_inv_rpow (zero_lt_one.trans hA').le hγ.ne'
  rw [hpow] at hlim
  exact not_le_of_gt (mul_lt_mul_of_pos_right (lt_add_one A) (Real.rpow_pos_of_pos ht β)) hlim

/-- Equivalent characterizations of a strict dilation gap for the source alone. -/
theorem gap_iff_growth (h : Primitive J f m) (hp : 0 < p) (hpm : p < m) :
    DilationGap J m ↔ ∃ β A : ℝ, 0 < β ∧ β < m - p ∧ 1 ≤ A ∧
      ∀ s t : ℝ, 0 < s → s ≤ t → H f p t / H f p s ≤ A * (t / s) ^ β := by
  refine ⟨growth_of_gap h hp hpm, fun hg => ?_⟩
  by_contra hn
  exact critical_excludes_growth (critical_source h (hp.trans hpm) hn) hg

end PLaplace.Scale
