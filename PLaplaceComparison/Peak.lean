module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Power sources and the maximum of the logarithmic slope

Scalar arguments in the proof of Theorem 1.4. Use `a = p - 1`, `D = (n - 1) d`,
`M = (n - 1) K`, `m t = M coth (K t)`, `h t = U(t)^d` and `z t = -U'(t)/U(t)`.
The threshold `d ≤ d_c` is then `D ≤ 2*a`. The functions are only constrained for
nonnegative radii. The analytic inputs are recorded explicitly in `Profile`.
-/

noncomputable section
namespace PLaplace.Peak

open Set Filter
open scoped Topology

/-- The manuscript's polynomial `Q` multiplied by the positive factor `n-1`. -/
def Q (a D M m z : ℝ) : ℝ := M ^ 2 - m ^ 2 + D * z * (m - a * z)

/-- The stationary point test below and at the threshold. At a stationary point
`m - a*z = h/z^a`, so positivity of the source makes this bound strict. -/
theorem belowThreshold {a D M m z : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hz : 0 < z)
    (hd : D ≤ 2 * a) (hc : a * z < m) (hq : 0 ≤ Q a D M m z) :
    z < M / a := by
  have hgap := sub_pos.mpr hc
  have hterm := mul_nonneg (sub_nonneg.mpr hd) (mul_pos hz hgap).le
  apply (lt_div_iff₀ ha).2
  apply (sq_lt_sq₀ (mul_pos hz ha).le hM.le).mp
  unfold Q at hq
  linarith only [hq, hterm, sq_pos_of_pos hgap]

/-- Completing the square at a nondegenerate maximum. Here
`D = 2*a*(1+δ)` means `δ = d/d_c - 1`. -/
theorem strictConstantComparison {a D M m z δ : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hz : 0 < z)
    (hd : D = 2 * a * (1 + δ)) (hδ : 0 < δ) (hδ' : δ < 1)
    (hq : 0 < Q a D M m z) :
    z < (M / a) / Real.sqrt (1 - δ ^ 2) ∧
      (M / a) / Real.sqrt (1 - δ ^ 2) < (M / a) / Real.sqrt (1 - δ) := by
  have hs : δ ^ 2 < δ := by nlinarith
  have hu : 0 < 1 - δ := sub_pos.mpr hδ'
  have hv : 0 < 1 - δ ^ 2 := sub_pos.mpr (hs.trans hδ')
  constructor
  · apply (lt_div_iff₀ (Real.sqrt_pos.mpr hv)).2
    apply (lt_div_iff₀ ha).2
    apply (sq_lt_sq₀ (by positivity) hM.le).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hv.le]
    unfold Q at hq
    rw [hd] at hq
    linarith only [hq, sq_nonneg (m - a * z * (1 + δ))]
  · exact div_lt_div_of_pos_left (div_pos hM ha) (Real.sqrt_pos.mpr hu)
      (Real.sqrt_lt_sqrt hu.le (by linarith))

/-- A local minimum cannot separate two higher local maxima.
`m₁ > m₂ > m₃` records the order of the three radii, while `hphase`
is the increase of `z/m` from the first peak to the valley. The two branches
use the sign of `D*z₂ - 2*m₂`, the partial derivative of `Q` in `m`. -/
theorem noValley {a D M m₁ m₂ m₃ z₁ z₂ z₃ : ℝ}
    (ha : 0 < a) (hD : 0 < D) (hm : 0 < m₂) (hz : 0 < z₂)
    (h12 : m₂ < m₁) (h23 : m₃ < m₂)
    (h1 : z₂ < z₁) (h3 : z₂ < z₃)
    (hphase : m₂ * z₁ < m₁ * z₂)
    (hq1 : 0 < Q a D M m₁ z₁) (hq2 : Q a D M m₂ z₂ ≤ 0)
    (hq3 : 0 < Q a D M m₃ z₃) : False := by
  unfold Q at hq1 hq2 hq3
  have hhalf : m₂ < 2 * a * z₂ := by
    by_contra! h
    have hm₁ := hm.trans h12
    have he := sub_pos.mpr hphase
    have hf := add_nonneg (mul_nonneg hm₁.le (sub_nonneg.mpr h)) (mul_pos ha he).le
    have hi := mul_nonneg (sq_nonneg M) (sub_nonneg.mpr
      ((sq_lt_sq₀ hm.le hm₁.le).mpr h12).le)
    have hj := mul_nonneg (mul_pos hD he).le hf
    linarith only [mul_pos hq1 (sq_pos_of_pos hm),
      mul_nonpos_of_nonpos_of_nonneg hq2 (sq_nonneg m₁), hi, hj]
  rcases le_or_gt (D * z₂) (2 * m₂) with h | h
  · have hd : D < 4 * a := by
      apply (mul_lt_mul_iff_of_pos_right hz).mp
      linarith only [h, hhalf]
    have ht := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h12.le)
    have hu := mul_nonneg (mul_pos hD (sub_pos.mpr hhalf)).le (sub_nonneg.mpr h1.le)
    have hv := mul_nonneg (mul_pos hD (sub_pos.mpr hd)).le (sq_nonneg (z₁ - z₂))
    linarith only [hq1, hq2, ht, hu, hv, sq_nonneg (2 * (m₁ - m₂) - D * (z₁ - z₂))]
  · have ht := mul_pos (sub_pos.mpr h) (sub_pos.mpr h23)
    have hu := mul_pos (mul_pos hD (sub_pos.mpr hhalf)) (sub_pos.mpr h3)
    have hv := mul_pos (mul_pos hD (sub_pos.mpr h23)) (sub_pos.mpr h3)
    have hw := mul_nonneg (mul_pos hD ha).le (sq_nonneg (z₃ - z₂))
    linarith only [hq2, hq3, ht, hu, hv, hw, sq_nonneg (m₂ - m₃)]

/-- Hypotheses for the one-dimensional argument. The Riccati equation is
imposed on the whole open half-line. The last two inputs encode the local
second derivative test, including nondegeneracy at local maxima. The phase
monotonicity is the reciprocal-power form of Corollary 4.2. -/
structure Profile (a D M : ℝ) (m h z : ℝ → ℝ) : Prop where
  a_pos : 0 < a
  D_pos : 0 < D
  M_pos : 0 < M
  m_pos : ∀ t > 0, 0 < m t
  h_pos : ∀ t > 0, 0 < h t
  m_decr : StrictAntiOn m (Ioi 0)
  z_zero : z 0 = 0
  z_pos : ∀ t > 0, 0 < z t
  z_cont : ContinuousOn z (Ici 0)
  z_limit : Tendsto z atTop (𝓝 (M / a))
  riccati : ∀ t > 0, HasDerivAt (fun r => z r ^ a)
    (h t + (a * z t - m t) * z t ^ a) t
  phase : StrictAntiOn (fun t => h t / (z t ^ a * z t)) (Ioi 0)
  max_sign : ∀ t > 0, IsLocalMax z t → 0 < Q a D M (m t) (z t)
  min_sign : ∀ t > 0, IsLocalMin z t → Q a D M (m t) (z t) ≤ 0

namespace Profile

variable {a D M : ℝ} {m h z : ℝ → ℝ} (P : Profile a D M m h z)

include P

/-- The critical point equation follows from Fermat's theorem for `z^a`. -/
theorem stationary {t : ℝ} (ht : 0 < t) (he : IsLocalExtr z t) :
    m t = a * z t + h t / z t ^ a := by
  have hnear : ∀ᶠ x in 𝓝 t, 0 < x := lt_mem_nhds ht
  have hpow : IsLocalExtr (fun x => z x ^ a) t := by
    rcases he with hmin | hmax
    · left
      change ∀ᶠ x in 𝓝 t, z t ≤ z x at hmin
      exact hmin.mono fun _ hx => Real.rpow_le_rpow (P.z_pos t ht).le hx P.a_pos.le
    · right
      change ∀ᶠ x in 𝓝 t, z x ≤ z t at hmax
      exact (hnear.and hmax).mono fun x hx =>
        Real.rpow_le_rpow (P.z_pos x hx.1).le hx.2 P.a_pos.le
  have hz := hpow.hasDerivAt_eq_zero (P.riccati t ht)
  rw [← sub_eq_iff_eq_add', eq_div_iff (Real.rpow_pos_of_pos (P.z_pos t ht) a).ne']
  linarith only [hz]

private theorem phaseOrder {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (h₁ : IsLocalMax z s) (h₂ : IsLocalMin z t) :
    m t * z s < m s * z t := by
  have ht := hs.trans hst
  have hphase : h t / (z t ^ a * z t) < h s / (z s ^ a * z s) :=
    P.phase hs ht hst
  have hmt : m t / z t < m s / z s := by
    rw [P.stationary hs (.inr h₁), P.stationary ht (.inl h₂),
      add_div, add_div, mul_div_cancel_right₀ _ (P.z_pos t ht).ne',
      mul_div_cancel_right₀ _ (P.z_pos s hs).ne', div_div, div_div]
    linarith only [hphase]
  exact (div_lt_div_iff₀ (P.z_pos t ht) (P.z_pos s hs)).mp hmt

private theorem overshoot {c : ℝ} (hc : 0 ≤ c) (h : M / a < z c) :
    ∃ r > 0, M / a < z r ∧ IsMaxOn z (Ici 0) r := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (P.z_limit.eventually_lt_const h)
  let R := max T c
  have hR : c ≤ R := le_max_right T c
  have hc' : c ∈ Icc 0 R := ⟨hc, hR⟩
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨c, hc'⟩
    (P.z_cont.mono Icc_subset_Ici_self)
  have hb : M / a < z r := h.trans_le (hmax hc')
  have hr' : 0 < r := by
    refine lt_of_le_of_ne hr.1 ?_
    intro he
    rw [← he, P.z_zero] at hb
    exact not_le_of_gt (div_pos P.M_pos P.a_pos) hb.le
  refine ⟨r, hr', hb, isMaxOn_iff.mpr ?_⟩
  intro x hx
  rcases le_total x R with h' | h'
  · exact hmax (show x ∈ Icc 0 R from ⟨hx, h'⟩)
  · exact (hT x ((le_max_left T c).trans h')).le.trans (hmax hc')

/-- At and below the threshold the limiting slope is the supremum.
No finite radius attains it. -/
theorem subcritical (hd : D ≤ 2 * a) :
    (∀ t ≥ 0, z t < M / a) ∧ IsLUB (z '' Ici 0) (M / a) := by
  have hmax : ∀ t > 0, IsLocalMax z t → z t < M / a := by
    intro t ht he
    have hc : a * z t < m t := by
      rw [P.stationary ht (.inr he)]
      exact lt_add_of_pos_right _ (div_pos (P.h_pos t ht) (Real.rpow_pos_of_pos (P.z_pos t ht) a))
    exact belowThreshold P.a_pos P.M_pos (P.z_pos t ht) hd hc (P.max_sign t ht he).le
  have hub : ∀ t ≥ 0, z t ≤ M / a := by
    intro t ht
    by_contra! h
    obtain ⟨r, hr, hrz, hmr⟩ := P.overshoot ht h
    exact not_le_of_gt hrz (hmax r hr (hmr.isLocalMax (Ici_mem_nhds hr))).le
  constructor
  · intro t ht
    rcases ht.eq_or_lt with he | ht'
    · rw [← he, P.z_zero]
      exact div_pos P.M_pos P.a_pos
    · apply lt_of_not_ge
      intro hge
      have hm : IsMaxOn z (Ici 0) t :=
        isMaxOn_iff.mpr fun x hx => (hub x hx).trans hge
      exact not_lt_of_ge hge (hmax t ht' (hm.isLocalMax (Ici_mem_nhds ht')))
  · constructor
    · rintro _ ⟨x, hx, rfl⟩
      exact hub x hx
    · intro b hb
      exact le_of_tendsto P.z_limit ((eventually_ge_atTop (0 : ℝ)).mono
        fun x hx => hb (mem_image_of_mem z (show x ∈ Ici 0 from hx)))

private theorem orderedMaxImpossible {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hmr : IsMaxOn z (Ici 0) r) (hms : IsMaxOn z (Ici 0) s) : False := by
  have hs := hr.trans hrs
  have hloc := hmr.isLocalMax (Ici_mem_nhds hr)
  have hloc' := hms.isLocalMax (Ici_mem_nhds hs)
  have hrs' : Icc r s ⊆ Ici 0 := fun _ hx => hr.le.trans hx.1
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hrs.le)
    (P.z_cont.mono hrs')
  have htr : z t < z r := by
    by_contra! h
    obtain ⟨u, hu, hu'⟩ := exists_between hrs
    have hu0 := hr.trans hu
    have hu1 : u ∈ Icc r s := ⟨hu.le, hu'.le⟩
    have hu2 : z u ≤ z t := (hmr (hrs' hu1)).trans h
    have hu3 : z r ≤ z u := h.trans (hmin hu1)
    have hmn : IsMinOn z (Icc r s) u :=
      isMinOn_iff.mpr fun x hx => hu2.trans (hmin hx)
    have hmx : IsMaxOn z (Ici 0) u :=
      isMaxOn_iff.mpr fun x hx => (hmr hx).trans hu3
    exact not_le_of_gt (P.max_sign u hu0 (hmx.isLocalMax (Ici_mem_nhds hu0)))
      (P.min_sign u hu0 (hmn.isLocalMin (Icc_mem_nhds hu hu')))
  have hts : z t < z s := htr.trans_le (hms (show r ∈ Ici 0 from hr.le))
  have hrt : r < t := lt_of_le_of_ne ht.1 fun he => htr.ne (congrArg z he.symm)
  have hts' : t < s := lt_of_le_of_ne ht.2 fun he => hts.ne (congrArg z he)
  have ht0 := hr.trans hrt
  have htmin := hmin.isLocalMin (Icc_mem_nhds hrt hts')
  exact noValley P.a_pos P.D_pos (P.m_pos t ht0) (P.z_pos t ht0)
    (P.m_decr hr ht0 hrt) (P.m_decr ht0 hs hts') htr hts
    (P.phaseOrder hr hrt hloc htmin) (P.max_sign r hr hloc)
    (P.min_sign t ht0 htmin) (P.max_sign s hs hloc')

/-- There is at most one positive radius attaining the supremum. -/
theorem uniqueMaximizer {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hmr : IsMaxOn z (Ici 0) r) (hms : IsMaxOn z (Ici 0) s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact (P.orderedMaxImpossible hr h hmr hms).elim
  · exact h
  · exact (P.orderedMaxImpossible hs h hms hmr).elim

/-- This tail condition follows in the paper from decay of the power source
when `d L > 2 K`. Under it the logarithmic slope must overshoot its limit,
and its maximum is attained at exactly one positive radius. -/
theorem peakOfTail
    (htail : ∀ᶠ t in atTop, h t < (m t - M) * z t ^ a) :
    ∃! r, 0 < r ∧ M / a < z r ∧ IsMaxOn z (Ici 0) r := by
  have hex : ∃ t ≥ 0, M / a < z t := by
    by_contra! hbound
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and htail)
    have hd : StrictAntiOn (fun t => z t ^ a) (Ici T) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici T)
      · intro t ht
        exact (P.riccati t (hT t ht).1).continuousAt.continuousWithinAt
      · intro t ht
        have hh := hT t (show t ∈ Ici T from interior_subset ht)
        rw [(P.riccati t hh.1).deriv]
        have hle := (le_div_iff₀ P.a_pos).mp (hbound t hh.1.le)
        have hmul := mul_le_mul_of_nonneg_right hle
          (Real.rpow_pos_of_pos (P.z_pos t hh.1) a).le
        linarith only [hmul, hh.2]
    obtain ⟨s, hs⟩ := exists_gt T
    have h₀ := (hT T le_rfl).1
    have hs₀ := h₀.trans hs
    have hlt : z s < z T := (Real.rpow_lt_rpow_iff (P.z_pos s hs₀).le
      (P.z_pos T h₀).le P.a_pos).mp (hd (mem_Ici.mpr le_rfl) hs.le hs)
    have hsL := hlt.trans_le (hbound T h₀.le)
    obtain ⟨t, ht, hst⟩ := ((eventually_gt_atTop s).and
      (P.z_limit.eventually_const_lt hsL)).exists
    exact not_le_of_gt (hd hs.le (hs.trans ht).le ht)
      (Real.rpow_le_rpow (P.z_pos s hs₀).le hst.le P.a_pos.le)
  obtain ⟨c, hc, hzc⟩ := hex
  obtain ⟨r, hr, hz, hm⟩ := P.overshoot hc hzc
  exact ⟨r, ⟨hr, hz, hm⟩, fun s hs => P.uniqueMaximizer hs.1 hr hs.2.2 hm⟩

/-- The strict comparison with both reference constants at the maximizing
radius in the range `d_c < d < 2 d_c`. -/
theorem peakBounds {δ : ℝ} (hd : D = 2 * a * (1 + δ)) (hδ : 0 < δ) (hδ' : δ < 1)
    (htail : ∀ᶠ t in atTop, h t < (m t - M) * z t ^ a) :
    ∃ r > 0, IsMaxOn z (Ici 0) r ∧ M / a < z r ∧
      z r < (M / a) / Real.sqrt (1 - δ ^ 2) ∧
      (M / a) / Real.sqrt (1 - δ ^ 2) < (M / a) / Real.sqrt (1 - δ) := by
  obtain ⟨r, ⟨hr, hzr, hm⟩, _⟩ := P.peakOfTail htail
  exact ⟨r, hr, hm, hzr, strictConstantComparison P.a_pos P.M_pos (P.z_pos r hr) hd hδ hδ'
    (P.max_sign r hr (hm.isLocalMax (Ici_mem_nhds hr)))⟩


/-- Exponential decay needed for `peakOfTail`. For a power source take
`W = -d log U`. The identity for `m` is the exponential expression for coth.
We prove the tail inequality by applying the mean value theorem to `W - c t`,
where `2 K < c < d L`. -/
theorem powerTail {K d : ℝ} {W : ℝ → ℝ}
    (hK : 0 < K) (hscale : d * M = K * D) (hd : 2 * a < D)
    (hW : ∀ t > 0, HasDerivAt W (d * z t) t)
    (hh : ∀ t > 0, h t = Real.exp (-W t))
    (hm : ∀ t > 0, (m t - M) * (Real.exp (2 * K * t) - 1) = 2 * M) :
    ∀ᶠ t in atTop, h t < (m t - M) * z t ^ a := by
  have hgap : 2 * K < d * (M / a) := by
    rw [← mul_div_assoc, hscale]
    apply (lt_div_iff₀ P.a_pos).mpr
    linarith only [mul_lt_mul_of_pos_left hd hK]
  obtain ⟨c, hc, hc'⟩ := exists_between hgap
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℝ)).and ((P.z_limit.const_mul d).eventually_const_lt hc'))
  let F := fun t => W t - c * t
  have hF : ∀ t ∈ Ici T, HasDerivAt F (d * z t - c * 1) t :=
    fun t ht => (hW t (hT t ht).1).sub ((hasDerivAt_id' t).const_mul c)
  have hmono : StrictMonoOn F (Ici T) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici T)
    · intro t ht
      exact (hF t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Ici T := interior_subset ht
      rw [(hF t ht').deriv, mul_one]
      exact sub_pos.mpr (hT t ht').2
  have hlo := div_pos P.M_pos P.a_pos
  have hhalf : 0 < M / a / 2 := half_pos hlo
  let J := 2 * M * (M / a / 2) ^ a
  have htwo : 0 < 2 * M := by linarith only [P.M_pos]
  have hJ : 0 < J := mul_pos htwo (Real.rpow_pos_of_pos hhalf a)
  have hlim := P.z_limit.eventually_const_lt (half_lt_self hlo)
  have hlarge := eventually_gt_atTop ((-Real.log J - F T) / (c - 2 * K))
  refine ((eventually_gt_atTop T).and (hlim.and hlarge)).mono ?_
  rintro t ⟨ht, hzt, hbig⟩
  have ht0 := (hT t ht.le).1
  have h₁ : h t * Real.exp (2 * K * t) < J := by
    rw [hh t ht0, ← Real.exp_add, ← Real.exp_log hJ, Real.exp_lt_exp]
    have hineq : F T < W t - c * t := hmono (mem_Ici.mpr le_rfl) ht.le ht
    linarith only [hineq, (div_lt_iff₀ (sub_pos.mpr hc)).mp hbig]
  have hexp : 1 < Real.exp (2 * K * t) := Real.one_lt_exp_iff.mpr (by positivity)
  apply (mul_lt_mul_iff_of_pos_right (sub_pos.mpr hexp)).mp
  rw [mul_right_comm (m t - M), hm t ht0]
  have h₂ : J < 2 * M * z t ^ a :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hhalf.le hzt P.a_pos) htwo
  linarith only [h₁, h₂, P.h_pos t ht0]

/-- For power profiles with `d > d_c`, there is a unique maximizing radius
and the maximum exceeds the limiting value. -/
theorem supercritical {K d : ℝ} {W : ℝ → ℝ}
    (hK : 0 < K) (hscale : d * M = K * D) (hd : 2 * a < D)
    (hW : ∀ t > 0, HasDerivAt W (d * z t) t)
    (hh : ∀ t > 0, h t = Real.exp (-W t))
    (hm : ∀ t > 0, (m t - M) * (Real.exp (2 * K * t) - 1) = 2 * M) :
    ∃! r, 0 < r ∧ M / a < z r ∧ IsMaxOn z (Ici 0) r :=
  P.peakOfTail (P.powerTail hK hscale hd hW hh hm)

end Profile

/-- The last limiting argument of Theorem 1.4(iii), along any sequence
`d i > dc` tending to `dc`. Here `δ i = C_{d i} - L` and `E i = exp(-2 K r_{d i})`.
The inputs are the integrated balance with a uniform quadratic error and
the decay of `E/(d-dc)`. The radial estimates giving those inputs are separate. -/
theorem normalizedPeakLimit {dc L C : ℝ} {d E δ : ℕ → ℝ}
    (hc : 0 < dc) (hd : ∀ i, dc < d i) (hp : ∀ i, 0 < E i)
    (hdlim : Tendsto d atTop (𝓝 dc))
    (hsmall : Tendsto (fun i => E i / (d i - dc)) atTop (𝓝 0))
    (hbalance : ∀ i,
      |δ i - 2 * L * E i / (1 + dc) + (2 * L * E i - δ i) / (1 + d i)| ≤ C * E i ^ 2) :
    Tendsto (fun i => δ i / ((d i - dc) * E i)) atTop
      (𝓝 (2 * L / (dc * (1 + dc)))) := by
  let err (i : ℕ) := δ i - 2 * L * E i / (1 + dc) + (2 * L * E i - δ i) / (1 + d i)
  let e (i : ℕ) := err i / ((d i - dc) * E i)
  have hbound : ∀ i, |e i| ≤ C * (E i / (d i - dc)) := by
    intro i
    have he := hp i
    have ht := sub_pos.mpr (hd i)
    dsimp only [e]
    rw [abs_div, abs_of_pos (mul_pos ht he)]
    apply (div_le_iff₀ (mul_pos ht he)).mpr
    calc
      |err i| ≤ C * E i ^ 2 := hbalance i
      _ = C * (E i / (d i - dc)) * ((d i - dc) * E i) := by
        rw [← mul_assoc, mul_assoc C, div_mul_cancel₀ _ ht.ne']
        ring
  have hu : Tendsto (fun i => C * (E i / (d i - dc))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsmall.const_mul C
  have hl : Tendsto (fun i => -(C * (E i / (d i - dc)))) atTop (𝓝 0) := by
    simpa only [neg_zero] using hu.neg
  have he : Tendsto e atTop (𝓝 0) := hl.squeeze hu
    (fun i => (abs_le.mp (hbound i)).1) (fun i => (abs_le.mp (hbound i)).2)
  have h₁ : Tendsto (fun i => 2 * L / (d i * (1 + dc))) atTop
      (𝓝 (2 * L / (dc * (1 + dc)))) :=
    tendsto_const_nhds.div (hdlim.mul_const _) (by positivity)
  have h₂ : Tendsto (fun i => (1 + d i) / d i * e i) atTop (𝓝 0) := by
    simpa only [mul_zero] using! (((hdlim.const_add 1).div hdlim hc.ne').mul he)
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  apply hsum.congr'
  refine Eventually.of_forall fun i => ?_
  have hdi := hc.trans (hd i)
  have hei := hp i
  have hti := sub_pos.mpr (hd i)
  have hci : 0 < 1 + dc := by positivity
  have hpi : 0 < 1 + d i := by positivity
  dsimp only [e, err]
  field_simp [hdi.ne', hei.ne', hti.ne', hci.ne', hpi.ne']
  ring

end PLaplace.Peak

end
