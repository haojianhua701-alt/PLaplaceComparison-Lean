module

public import PLaplaceComparison.Scale
public import PLaplaceComparison.Extremal
public import PLaplaceComparison.RadialCritical
public import PLaplaceComparison.Inheritance
public import PLaplaceComparison.TrialSpeed
public import PLaplaceComparison.PositiveSource
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Extension of the source below a prescribed height

For Corollary 4.1 we interpolate the logarithmic derivative of the normalized
source with β/(2s). Integrating gives an actual positive C² extension on the
whole positive half-line. Its elasticity controls both the dilation ratio
and the Pohozaev inequality used for subcritical growth.
-/

namespace PLaplace.HeightExtension

open Set Filter Topology MeasureTheory

variable {H f : ℝ → ℝ} {p q β B B' : ℝ}

/-- A logarithmic derivative that agrees with the original up to B and with
the derivative of (β/2) log s from B' onwards. -/
private theorem cutoff_log_derivative
    (hBB : B < B') (hβ : 0 < β) (hH : ContDiffOn ℝ 2 H (Ioi 0))
    (hpos : ∀ s > 0, 0 < H s)
    (hel : ∀ s ∈ Ioo 0 B', 0 ≤ s * deriv H s ∧ s * deriv H s ≤ β * H s) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Ioi 0) ∧
      (∀ s ≤ B, φ s = deriv H s / H s) ∧
      (∀ s ≥ B', φ s = β / 2 / s) ∧
      ∀ s > 0, 0 ≤ s * φ s ∧ s * φ s ≤ β := by
  let χ (s : ℝ) := Real.smoothTransition ((B' - s) / (B' - B))
  let φ (s : ℝ) := χ s * (deriv H s / H s) + (1 - χ s) * (β / 2 / s)
  have hχ : ContDiff ℝ 1 χ :=
    (Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_const.sub contDiff_id).div_const (B' - B))
  have hχ1 : ContDiffOn ℝ 1 χ (Ioi 0) := hχ.contDiffOn
  have hH1 : ContDiffOn ℝ 1 H (Ioi 0) := hH.of_le (by norm_num)
  have hd : ContDiffOn ℝ 1 (deriv H) (Ioi 0) :=
    hH.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hφ : ContDiffOn ℝ 1 φ (Ioi 0) :=
    (hχ1.mul (hd.fun_div hH1 (fun x hx => (hpos x hx).ne'))).add
      ((contDiffOn_const.sub hχ1).mul
        (contDiffOn_const.fun_div contDiffOn_id (fun x hx => (show 0 < x from hx).ne')))
  have htail (s : ℝ) (hs : B' ≤ s) : φ s = β / 2 / s := by
    have he : χ s = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr hBB.le))
    simp only [φ, he, zero_mul, sub_zero, one_mul, zero_add]
  refine ⟨φ,hφ,?_,htail,?_⟩
  · intro s hs
    have he : χ s = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hBB)).mpr (by linarith))
    simp only [φ, he, one_mul, sub_self, zero_mul, add_zero]
  intro s hs
  rcases lt_or_ge s B' with hlt | hge
  · have hc : 0 ≤ χ s := Real.smoothTransition.nonneg _
    have hc' : 0 ≤ 1 - χ s := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have h := hel s ⟨hs,hlt⟩
    have hu := (div_le_iff₀ (hpos s hs)).mpr h.2
    have he : s * φ s =
        χ s * (s * deriv H s / H s) + (1 - χ s) * (β / 2) := by
      unfold φ
      rw [mul_add, mul_left_comm s (χ s), ← mul_div_assoc,
        mul_left_comm s (1 - χ s), mul_div_cancel₀ _ hs.ne']
    rw [he]
    constructor
    · exact add_nonneg (mul_nonneg hc (div_nonneg h.1 (hpos s hs).le))
        (mul_nonneg hc' (half_pos hβ).le)
    calc
      _ ≤ χ s * β + (1 - χ s) * β :=
        add_le_add (mul_le_mul_of_nonneg_left hu hc)
          (mul_le_mul_of_nonneg_left (half_le_self hβ.le) hc')
      _ = β := by ring
  rw [htail s hge, mul_div_cancel₀ _ hs.ne']
  exact ⟨(half_pos hβ).le,half_le_self hβ.le⟩

private theorem integrable_between {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable φ volume a b :=
  (hφ.mono (show uIcc a b ⊆ Ioi 0 from fun _ hx => (lt_min ha hb).trans_le hx.1)).intervalIntegrable

/-- Integrating from B never requires integrability at zero. -/
private theorem log_extension
    (hB : 0 < B) (hBB : B < B') (hβ : 0 < β)
    (hH : ContDiffOn ℝ 2 H (Ioi 0)) (hpos : ∀ s > 0, 0 < H s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Ioi 0))
    (hleft : ∀ s ≤ B, φ s = deriv H s / H s)
    (htail : ∀ s ≥ B', φ s = β / 2 / s) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Ioi 0) ∧
      (∀ s > 0, HasDerivAt F (φ s) s) ∧
      (∀ s ∈ Ioc 0 B, F s = Real.log (H s)) ∧ Tendsto F atTop atTop := by
  let F (s : ℝ) := Real.log (H B) + ∫ x in B..s, φ x
  have hc := hφ.continuousOn
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt F (φ s) s :=
    (intervalIntegral.integral_hasDerivAt_right (integrable_between hc hB hs)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hs)
      (hc.continuousAt (isOpen_Ioi.mem_nhds hs))).const_add (Real.log (H B))
  refine ⟨F,?_,hd,?_,?_⟩
  · apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
    exact ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt,
      by simp, hφ.congr (fun s hs => (hd s hs).deriv)⟩
  · intro s hs
    have he : (∫ x in B..s, φ x) = Real.log (H s) - Real.log (H B) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => Real.log (H x)) _ (integrable_between hc hB hs.1)
      rw [uIcc_of_ge hs.2]
      intro x hx
      have hx0 := hs.1.trans_le hx.1
      rw [hleft x hx.2]
      exact ((hH.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioi.mem_nhds hx0)).hasDerivAt.log (hpos x hx0).ne'
    unfold F
    rw [he]
    ring
  have hB' := hB.trans hBB
  have he (s : ℝ) (hs : B' ≤ s) :
      F s = F B' + (β / 2 * Real.log s - β / 2 * Real.log B') := by
    have hI : (∫ x in B'..s, φ x) = β / 2 * Real.log s - β / 2 * Real.log B' := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => β / 2 * Real.log x) _ (integrable_between hc hB' (hB'.trans_le hs))
      rw [uIcc_of_le hs]
      intro x hx
      rw [htail x hx.1, div_eq_mul_inv (β / 2) x]
      exact (Real.hasDerivAt_log (hB'.trans_le hx.1).ne').const_mul (β / 2)
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_between hc hB hB')
      (integrable_between hc hB' (hB'.trans_le hs)), hI, add_assoc]
  apply tendsto_atTop.2
  intro y
  filter_upwards [eventually_ge_atTop B', Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((y - F B' + β / 2 * Real.log B') / (β / 2)))] with s hs hlog
  rw [he s hs]
  have hl := (div_le_iff₀ (half_pos hβ)).mp hlog
  linarith only [hl]

/-- Extension of the normalized source, independent of any equation or solution. -/
theorem extend_normalized
    (hB : 0 < B) (hBB : B < B') (hβ : 0 < β)
    (hH : ContDiffOn ℝ 2 H (Ioi 0)) (hpos : ∀ s > 0, 0 < H s)
    (h0 : Tendsto H (𝓝[>] 0) (𝓝 0))
    (hel : ∀ s ∈ Ioo 0 B', 0 ≤ s * deriv H s ∧ s * deriv H s ≤ β * H s) :
    ∃ G : ℝ → ℝ, ContDiffOn ℝ 2 G (Ioi 0) ∧ (∀ s > 0, 0 < G s) ∧
      EqOn G H (Ioc 0 B) ∧ Tendsto G (𝓝[>] 0) (𝓝 0) ∧ Tendsto G atTop atTop ∧
      ∀ s > 0, 0 ≤ s * deriv G s ∧ s * deriv G s ≤ β * G s := by
  obtain ⟨φ,hφ,hl,ht,hb⟩ := cutoff_log_derivative hBB hβ hH hpos hel
  obtain ⟨F,hF,hd,he,htop⟩ := log_extension hB hBB hβ hH hpos hφ hl ht
  let G (s : ℝ) := Real.exp (F s)
  have hG (s : ℝ) : 0 < G s := Real.exp_pos _
  have heq : EqOn G H (Ioc 0 B) := by
    intro s hs
    exact (congrArg Real.exp (he s hs)).trans (Real.exp_log (hpos s hs.1))
  refine ⟨G,hF.exp,fun s _ => hG s,heq,?_,Real.tendsto_exp_atTop.comp htop,?_⟩
  · apply h0.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hB)] with s hs hlt
    exact (heq ⟨hs,le_of_lt hlt⟩).symm
  intro s hs
  have hder : deriv G s = G s * φ s := (hd s hs).exp.deriv
  rw [hder, mul_left_comm s (G s), mul_comm β (G s)]
  exact ⟨mul_nonneg (hG s).le (hb s hs).1,
    mul_le_mul_of_nonneg_left (hb s hs).2 (hG s).le⟩

/-- A derivative bound for the source gives the integral inequality at zero.
The positive extension is used only to take a primitive continuous at zero. -/
theorem pohozaev_of_derivative
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hm : MonotoneOn f (Ioi 0)) (hder : ∀ s > 0, s * deriv f s ≤ (p - 1 + β) * f s)
    (hq : β < q - p) : ∀ s > 0, s * f s ≤ q * (∫ x in (0 : ℝ)..s, f x) := by
  obtain ⟨g,hg,_,he,hi⟩ := Existence.positive_extension hpos hm hf.continuousOn
  obtain ⟨hc,hJ⟩ := Existence.integral_from_zero hg
  let D (s : ℝ) := q * (∫ x in (0 : ℝ)..s, g x) - s * g s
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt D (q * g s - (1 * g s + s * deriv f s)) s := by
    have hfg : g =ᶠ[𝓝 s] f := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact he t ht
    have hg' : HasDerivAt g (deriv f s) s :=
      ((hf.differentiableOn (by norm_num)).differentiableAt
        (Ioi_mem_nhds hs)).hasDerivAt.congr_of_eventuallyEq hfg
    exact ((hJ s hs).const_mul q).fun_sub ((hasDerivAt_id' s).fun_mul hg')
  have hmono : MonotoneOn D (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuousOn_const.mul hc).sub (continuousOn_id.mul hg)
    · rw [interior_Ici]
      exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro s hs
    rw [(hd s hs).deriv, he s hs]
    have hle := mul_le_mul_of_nonneg_right hq.le (hpos s hs).le
    linarith only [hle,hder s hs]
  intro s hs
  have h := hmono (show (0:ℝ) ∈ Ici 0 from le_rfl) hs.le hs.le
  simp only [D, intervalIntegral.integral_same, mul_zero, zero_mul, sub_zero,
    hi s hs, he s hs] at h
  exact sub_nonneg.mp h

/-- Recover the unnormalized derivative estimate by the product rule. -/
private theorem multiply_by_power (hp : 1 < p)
    (hH : ContDiffOn ℝ 2 H (Ioi 0)) (hpos : ∀ s > 0, 0 < H s)
    (hel : ∀ s > 0, 0 ≤ s * deriv H s ∧ s * deriv H s ≤ β * H s) :
    let g (s : ℝ) := s ^ (p - 1) * H s
    MonotoneOn g (Ioi 0) ∧ ∀ s > 0, s * deriv g s ≤ (p - 1 + β) * g s := by
  let g (s : ℝ) := s ^ (p - 1) * H s
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt g
      ((p - 1) * s ^ (p - 1 - 1) * H s + s ^ (p - 1) * deriv H s) s :=
    (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hs.ne')).fun_mul
      ((hH.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
  have he (s : ℝ) (hs : 0 < s) :
      s * deriv g s = (p - 1) * g s + s ^ (p - 1) * (s * deriv H s) := by
    rw [(hd s hs).deriv, mul_add, mul_left_comm s (s ^ (p - 1))]
    congr 1
    unfold g
    rw [Real.rpow_sub_one hs.ne']
    field_simp
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    intro s hs
    have hs0 : 0 < s := interior_subset hs
    have hsg : 0 < g s := mul_pos (Real.rpow_pos_of_pos hs0 _) (hpos _ hs0)
    have hnn : 0 ≤ s * deriv g s := by
      rw [he s hs0]
      exact add_nonneg (mul_pos (sub_pos.mpr hp) hsg).le
        (mul_nonneg (Real.rpow_nonneg hs0.le _) (hel s hs0).1)
    exact le_of_not_gt (fun hlt => (mul_neg_of_pos_of_neg hs0 hlt).not_ge hnn)
  intro s hs
  change s * deriv g s ≤ (p - 1 + β) * g s
  rw [he s hs, add_mul]
  apply add_le_add le_rfl
  unfold g
  rw [mul_left_comm β]
  exact mul_le_mul_of_nonneg_left (hel s hs).2 (Real.rpow_nonneg hs.le _)

/-- The source extension in Corollary 4.1. The growth parameters are σ = 0,
A₀ = 1 and L = p - 1 + β. The exponent q can be any number greater than p + β. -/
theorem source_extension
    (hp : 1 < p) (hB : 0 < B) (hBB : B < B') (hβ : 0 < β)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (h0 : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 0))
    (hel : ∀ s ∈ Ioo 0 B', 0 ≤ s * deriv (Scale.H f p) s ∧
      s * deriv (Scale.H f p) s ≤ β * Scale.H f p s) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Ioi 0) ∧ (∀ s > 0, 0 < g s) ∧
      MonotoneOn g (Ioi 0) ∧ EqOn g f (Ioc 0 B) ∧
      Tendsto (Scale.H g p) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (Scale.H g p) atTop atTop ∧
      (∀ s > 0, 0 ≤ s * deriv (Scale.H g p) s ∧
        s * deriv (Scale.H g p) s ≤ β * Scale.H g p s) ∧
      (∀ s > 0, s * deriv g s ≤ (p - 1 + β) * g s) ∧
      (∀ s t : ℝ, 0 < s → s ≤ t → Scale.H g p t / Scale.H g p s ≤ (t / s) ^ β) ∧
      ∀ q : ℝ, β < q - p → Existence.Subcritical g p q 0 := by
  have hpow : ContDiffOn ℝ 2 (fun s : ℝ => s ^ (p - 1)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne (fun x hx => (show 0 < x from hx).ne')
  have hH : ContDiffOn ℝ 2 (Scale.H f p) (Ioi 0) :=
    hf.fun_div hpow (fun x hx => (Real.rpow_pos_of_pos hx _).ne')
  have hHp (s : ℝ) (hs : 0 < s) : 0 < Scale.H f p s :=
    div_pos (hpos s hs) (Real.rpow_pos_of_pos hs _)
  obtain ⟨G,hG,hGp,he,hz,ht,hder⟩ := extend_normalized hB hBB hβ hH hHp h0 hel
  let g (s : ℝ) := s ^ (p - 1) * G s
  have hg : ContDiffOn ℝ 2 g (Ioi 0) := hpow.mul hG
  have hgp (s : ℝ) (hs : 0 < s) : 0 < g s :=
    mul_pos (Real.rpow_pos_of_pos hs _) (hGp s hs)
  have hm : MonotoneOn g (Ioi 0) ∧ ∀ s > 0, s * deriv g s ≤ (p - 1 + β) * g s :=
    multiply_by_power hp hG hGp hder
  have heq (s : ℝ) (hs : 0 < s) : Scale.H g p s = G s :=
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hs (p - 1)).ne'
  have hr (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      Scale.H g p t / Scale.H g p s ≤ (t / s) ^ β := by
    rw [heq t (hs.trans_le hst), heq s hs]
    exact Existence.dilation_of_derivative le_rfl hGp
      (fun x hx => (hG.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hx))
      (fun x hx => (hder x hx).2) s hs t hst
  refine ⟨g,hg,hgp,hm.1,?_,?_,?_,?_,hm.2,hr,?_⟩
  · intro s hs
    unfold g
    rw [he hs, Scale.H, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hs.1 _).ne']
  · apply hz.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (heq s hs).symm
  · exact ht.congr' ((eventually_gt_atTop (0:ℝ)).mono (fun s hs => (heq s hs).symm))
  · intro s hs
    have he' : Scale.H g p =ᶠ[𝓝 s] G := by
      filter_upwards [Ioi_mem_nhds hs] with t ht'
      exact heq t ht'
    rw [he'.deriv_eq, heq s hs]
    exact hder s hs
  intro q hq
  refine ⟨pohozaev_of_derivative hg hgp hm.1 hm.2 hq, β, 1, hβ, hq, le_rfl, ?_⟩
  intro s t hs hst
  rw [one_mul]
  exact hr s t hs hst

/-- A strict bound at B excludes every height at or above B for the extended
source. Only the value at B is needed from the agreement of the two sources. -/
theorem height_lt_of_bound {g : ℝ → ℝ} {b C : ℝ}
    (hp : 1 < p) (hB : 0 < B)
    (hg : ContDiffOn ℝ 2 g (Ioi 0)) (hpos : ∀ s > 0, 0 < g s)
    (he : EqOn g f (Ioc 0 B))
    (hel : ∀ s > 0, 0 ≤ s * deriv (Scale.H g p) s)
    (hb : Scale.H g p b ^ (1 / p) ≤ C) (hC : C < Scale.H f p B ^ (1 / p)) :
    b < B := by
  have hpow : ContDiffOn ℝ 2 (fun s : ℝ => s ^ (p - 1)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne (fun x hx => (show 0 < x from hx).ne')
  have hH : ContDiffOn ℝ 2 (Scale.H g p) (Ioi 0) :=
    hg.fun_div hpow (fun x hx => (Real.rpow_pos_of_pos hx _).ne')
  have hm : MonotoneOn (Scale.H g p) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _) hH.continuousOn
    · exact (hH.differentiableOn (by norm_num)).mono interior_subset
    intro x hx
    have hx0 : 0 < x := interior_subset hx
    exact le_of_not_gt (fun hlt => (mul_neg_of_pos_of_neg hx0 hlt).not_ge (hel x hx0))
  have hval : Scale.H g p B = Scale.H f p B := by
    unfold Scale.H
    rw [he (show B ∈ Ioc 0 B from ⟨hB,le_rfl⟩)]
  have hposB : 0 < Scale.H g p B := div_pos (hpos B hB) (Real.rpow_pos_of_pos hB _)
  rw [← hval] at hC
  by_contra! hle
  have hmon := Real.rpow_le_rpow hposB.le (hm hB (hB.trans_le hle) hle)
    (one_div_pos.mpr (zero_lt_one.trans hp)).le
  exact (hb.trans_lt hC).not_ge hmon


/-! ## Entire radial profiles and their largest allowed height -/

open Existence
variable {m : ℕ} {k b : ℝ} {g S U V Y Z : ℝ → ℝ}

/-- The radial equations for a source known only below B. No monotonicity
of the original source at heights above B is imposed. -/
structure ProfileBelow (m : ℕ) (p B : ℝ) (S f U Y : ℝ → ℝ) : Prop where
  hm : 0 < m
  hp : 1 < p
  initial : U 0 ≤ B
  pos : ∀ r ≥ 0, 0 < U r
  nonneg : ∀ r ≥ 0, 0 ≤ Y r
  pole : Y 0 = 0
  cu : ContinuousOn U (Ici 0)
  cy : ContinuousOn Y (Ici 0)
  du : ∀ r > 0, HasDerivAt U (-Y r) r
  flux : ∀ r > 0, HasDerivAt (fun t => S t ^ m * Y t ^ (p - 1)) (S r ^ m * f (U r)) r

def admissibleBelow (m : ℕ) (p B : ℝ) (f : ℝ → ℝ) (k : ℝ) : Set ℝ :=
  {b | ∃ U Y, ProfileBelow m p B (weight k) f U Y ∧ U 0 = b}

private theorem below_initial (hcu : ContinuousOn U (Ici 0))
    (hY : ∀ r ≥ 0, 0 ≤ Y r) (hd : ∀ r > 0, HasDerivAt U (-Y r) r)
    (r : ℝ) (hr : 0 ≤ r) : U r ≤ U 0 := by
  have hmono : AntitoneOn U (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hcu
    · rw [interior_Ici]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro t ht
    rw [(hd t ht).deriv]
    exact neg_nonpos.mpr (hY t (le_of_lt ht))
  exact hmono le_rfl hr hr

theorem profileBelow_iff (hc : ContinuousOn g (Ioi 0)) (hpos : ∀ s > 0, 0 < g s)
    (hm : MonotoneOn g (Ioi 0)) (he : EqOn g f (Ioc 0 B)) :
    ProfileBelow m p B S f U Y ↔ Radial m p S g U Y ∧ U 0 ≤ B := by
  constructor
  · intro h
    refine ⟨⟨h.hm,h.hp,h.pos,h.nonneg,h.pole,h.cu,h.cy,h.du,?_,hpos,hm,hc⟩,h.initial⟩
    intro r hr
    have hu : U r ∈ Ioc 0 B :=
      ⟨h.pos r hr.le,(below_initial h.cu h.nonneg h.du r hr.le).trans h.initial⟩
    rw [he hu]
    exact h.flux r hr
  rintro ⟨h,hb⟩
  refine ⟨h.hm,h.hp,hb,h.pos,h.nonneg,h.pole,h.cu,h.cy,h.du,?_⟩
  intro r hr
  have hu : U r ∈ Ioc 0 B :=
    ⟨h.pos r hr.le,(below_initial h.cu h.nonneg h.du r hr.le).trans hb⟩
  rw [← he hu]
  exact h.flux r hr

/-- The truncated admissible set is independent of the chosen extension. -/
theorem admissibleBelow_eq (m : ℕ) (p k : ℝ) (hc : ContinuousOn g (Ioi 0))
    (hpos : ∀ s > 0, 0 < g s) (hm : MonotoneOn g (Ioi 0)) (he : EqOn g f (Ioc 0 B)) :
    admissibleBelow m p B f k = admissible m p g k ∩ Iic B := by
  ext b
  constructor
  · rintro ⟨U,Y,h,rfl⟩
    obtain ⟨hu,hb⟩ := (profileBelow_iff hc hpos hm he).mp h
    exact ⟨⟨U,Y,hu,rfl⟩,hb⟩
  rintro ⟨⟨U,Y,h,rfl⟩,hb⟩
  exact ⟨U,Y,(profileBelow_iff hc hpos hm he).mpr ⟨h,hb⟩,rfl⟩

private theorem initial_of_radial (h : Radial m p S g U Y) :
    InitialBranch m p S g U Y :=
  ⟨h.hm,h.hp,h.pos _ le_rfl,h.nonneg,h.pole,h.cu,h.cy,
    fun _ hr _ => h.du _ hr,fun _ hr _ => h.flux _ hr,h.fpos,h.fmono,h.fc⟩

theorem profileBelow_unique (hk : 0 ≤ k) (hg : ContDiffOn ℝ 2 g (Ioi 0))
    (hpos : ∀ s > 0, 0 < g s) (hm : MonotoneOn g (Ioi 0)) (he : EqOn g f (Ioc 0 B))
    (h : ProfileBelow m p B (weight k) f U Y) (h' : ProfileBelow m p B (weight k) f V Z)
    (h0 : U 0 = V 0) : EqOn U V (Ici 0) ∧ EqOn Y Z (Ici 0) := by
  have a := ((profileBelow_iff hg.continuousOn hpos hm he).mp h).1
  have b' := ((profileBelow_iff hg.continuousOn hpos hm he).mp h').1
  have heq (r : ℝ) (hr : 0 ≤ r) : U r = V r ∧ Y r = Z r := by
    have hr' : 0 < r + 1 := by linarith
    have hu := (initial_of_radial a).unique_to_endpoint (initial_of_radial b')
      (weight_cont k).continuousOn (weight_pos k hk) (Hyperbolic.sourceLip_of_c2 hg)
      h0 hr' (fun t ht => a.pos t ht.1)
    have hmem : r ∈ Icc 0 (r + 1) := ⟨hr,by linarith⟩
    exact ⟨hu.1 hmem,hu.2 hmem⟩
  exact ⟨fun r hr => (heq r hr).1,fun r hr => (heq r hr).2⟩

/-- Closedness of the graph at positive height needs no initial choice
of the source value at zero. -/
private theorem closed_admissible (hm : 0 < m) (hp : 1 < p)
    (hg : ContDiffOn ℝ 2 g (Ioi 0)) (hpos : ∀ s > 0, 0 < g s)
    (hmon : MonotoneOn g (Ioi 0)) (hk : 0 ≤ k) (hb : 0 < b)
    {κ u : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (hu : ∀ n, u n ∈ admissible m p g (κ n))
    (ht : Tendsto κ atTop (𝓝 k)) (hl : Tendsto u atTop (𝓝 b)) :
    b ∈ admissible m p g k := by
  obtain ⟨G,hG,hGm,he,_⟩ := positive_extension hpos hmon hg.continuousOn
  have hGp (x : ℝ) (hx : 0 < x) : 0 < G x := by rw [he x hx]; exact hpos x hx
  have heq := admissible_congr (m := m) (p := p) he
  rw [← heq] at hu ⊢
  exact admissible_limit hm hp hG hGp hGm (sourceLip_congr he (Hyperbolic.sourceLip_of_c2 hg))
    hk hb hκ hu ht hl

private theorem greatest_in_cut (hm : 0 < m) (hp : 1 < p) (hk : 0 < k) (hB : 0 < B)
    (hg : ContDiffOn ℝ 2 g (Ioi 0)) (hpos : ∀ s > 0, 0 < g s)
    (hmon : MonotoneOn g (Ioi 0)) (hz : Tendsto (Scale.H g p) (𝓝[>] 0) (𝓝 0)) :
    IsGreatest (admissible m p g k ∩ Iic B) (sSup (admissible m p g k ∩ Iic B)) := by
  have hp0 := zero_lt_one.trans hp
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have he : 0 < ((m:ℝ) * k / p) ^ p := Real.rpow_pos_of_pos (div_pos (mul_pos hm0 hk) hp0) _
  obtain ⟨a,ha,hsmall⟩ := Hyperbolic.small_height_interval hm hp hk hg.continuousOn
    hpos hmon hz he.le (fun h => (he.ne h).elim)
  have hne : (admissible m p g k ∩ Iic B).Nonempty := by
    obtain ⟨b',hb',hlt⟩ := exists_between (lt_min ha hB)
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hlt
    obtain ⟨U,Y,h,h0,_⟩ := hsmall b' ⟨hb',h1⟩
    rw [← weight_hyperbolic hk] at h
    exact ⟨b',⟨U,Y,h,h0⟩,h2.le⟩
  have hbd : BddAbove (admissible m p g k ∩ Iic B) := ⟨B,fun _ hx => hx.2⟩
  obtain ⟨u,_,hl,hu⟩ := exists_seq_tendsto_sSup hne hbd
  have hsup := (admissible_pos (hu 0).1).trans_le (le_csSup hbd (hu 0))
  have hmem := closed_admissible hm hp hg hpos hmon hk.le hsup (κ := fun _ => k)
    (fun _ => hk.le) (fun n => (hu n).1) tendsto_const_nhds hl
  exact ⟨⟨hmem,csSup_le hne (fun _ hx => hx.2)⟩,fun _ hx => le_csSup hbd hx⟩

private theorem flat_not_admissible (hg : ContDiffOn ℝ 2 g (Ioi 0))
    (hpos : ∀ s > 0, 0 < g s) (hmon : MonotoneOn g (Ioi 0))
    (hsub : Subcritical g p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) 0) :
    b ∉ admissible m p g 0 := by
  obtain ⟨G,hG,_,he,hI⟩ := positive_extension hpos hmon hg.continuousOn
  rw [← admissible_congr he]
  rintro ⟨U,Y,h,_⟩
  rw [weight_flat] at h
  obtain ⟨β',A,hβ',hβq,hA,hr⟩ := hsub.2
  have hsub' : Subcritical G p (((m:ℝ)+1)*p/((m:ℝ)+1-p)) 0 := by
    refine ⟨?_,β',A,hβ',hβq,hA,?_⟩
    · intro s hs
      rw [hI s hs,he s hs]
      exact hsub.1 s hs
    intro s t hs hst
    unfold Scale.H
    rw [he t (hs.trans_le hst),he s hs]
    exact hr s t hs hst
  obtain ⟨r,hr',hz,_⟩ := (initial_of_radial h).lemma_3_4 hG
    (fun _ => hsub'.1) (fun _ => hsub'.2)
  exact (h.pos _ hr'.le).ne' hz

/-- The maximum among the profiles below B exists for every k > 0.
It tends to zero as k decreases to zero: a positive limit point would give
an entire Euclidean profile for a subcritical source. -/
theorem largest_height_and_limit
    (hm : 0 < m) (hp : 1 < p) (hB : 0 < B) (hBB : B < B') (hβ : 0 < β)
    (hβq : β < ((m:ℝ)+1)*p/((m:ℝ)+1-p) - p)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (h0 : Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 0))
    (hel : ∀ s ∈ Ioo 0 B', 0 ≤ s * deriv (Scale.H f p) s ∧
      s * deriv (Scale.H f p) s ≤ β * Scale.H f p s) :
    (∀ k > 0, IsGreatest (admissibleBelow m p B f k) (sSup (admissibleBelow m p B f k))) ∧
      Tendsto (fun k => sSup (admissibleBelow m p B f k)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨g,hg,hgp,hgm,he,hz,_,_,_,_,hsub⟩ :=
    source_extension hp hB hBB hβ hf hpos h0 hel
  let M (k : ℝ) := sSup (admissibleBelow m p B f k)
  have hmax (k : ℝ) (hk : 0 < k) : IsGreatest (admissibleBelow m p B f k) (M k) := by
    unfold M
    rw [admissibleBelow_eq m p k hg.continuousOn hgp hgm he]
    exact greatest_in_cut hm hp hk hB hg hgp hgm hz
  have hmem (k : ℝ) (hk : 0 < k) : M k ∈ admissible m p g k ∩ Iic B := by
    rw [← admissibleBelow_eq m p k hg.continuousOn hgp hgm he]
    exact (hmax k hk).1
  refine ⟨hmax,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact ha.trans (admissible_pos (hmem k hk).1)
  intro a ha
  by_contra hbad
  have hnear : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := self_mem_nhdsWithin
  obtain ⟨κ,hκ,hbad'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hbad).and_eventually hnear)
  have hb (n : ℕ) : M (κ n) ∈ Icc a B :=
    ⟨le_of_not_gt (hbad' n).1,(hmem _ (hbad' n).2).2⟩
  obtain ⟨b',hb',φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hb
  have hx := closed_admissible hm hp hg hgp hgm le_rfl (ha.trans_le hb'.1)
    (κ := κ ∘ φ) (fun n => (hbad' (φ n)).2.le) (fun n => (hmem _ (hbad' (φ n)).2).1)
    ((hκ.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop) hlim
  exact flat_not_admissible hg hgp hgm (hsub _ hβq) hx

/-! ## A uniform bound on the curvature scale of an entire profile -/

/-- Data for a source normalized to take the value one at the central height
one. Each of the fields is obtained from the original source below. -/
private structure UnitSource (F : ℝ → ℝ) (p β q : ℝ) : Prop where
  cont : ContinuousOn F (Ici 0)
  pos : ∀ x > 0, 0 < F x
  mono : MonotoneOn F (Ici 0)
  lip : SourceLip F
  one : F 1 = 1
  growth : ∀ x > 0, ∀ y ≥ x, F y / F x ≤ (y / x) ^ (p - 1 + β)
  integral : ∀ s > 0, s * F s ≤ q * (∫ x in (0 : ℝ)..s, F x)

private theorem unit_source_of_admissible
    (hp : 1 < p) (hq : β < q - p) (hg : ContDiffOn ℝ 2 g (Ioi 0))
    (hpos : ∀ s > 0, 0 < g s) (hmon : MonotoneOn g (Ioi 0))
    (hd : ∀ s > 0, s * deriv g s ≤ (p - 1 + β) * g s)
    (ha : b ∈ admissible m p g k) :
    ∃ F : ℝ → ℝ, UnitSource F p β q ∧ 1 ∈ admissible m p F (k / factor g p b) := by
  have hb := admissible_pos ha
  obtain ⟨G,hG,hGm,he,hI⟩ := positive_extension hpos hmon hg.continuousOn
  have hGp (x : ℝ) (hx : 0 < x) : 0 < G x := by rw [he x hx]; exact hpos x hx
  have hL := sourceLip_congr he (Hyperbolic.sourceLip_of_c2 hg)
  have hscale : ∀ x > 0, ∀ y ≥ x, G y / G x ≤ (y / x) ^ (p - 1 + β) := by
    intro x hx y hy
    rw [he y (hx.trans_le hy),he x hx]
    exact dilation_of_derivative le_rfl hpos
      (fun t ht => (hg.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds ht))
      hd x hx y hy
  have hGint (x : ℝ) (hx : 0 < x) : x * G x ≤ q * (∫ t in (0:ℝ)..x, G t) := by
    rw [he x hx, hI x hx]
    exact pohozaev_of_derivative hg hpos hmon hd hq x hx
  refine ⟨normalized G b,⟨normalized_cont hb hG,normalized_pos hb hGp,
    normalized_mono hb (hGp b hb) hGm,normalized_lip hb hGp hL,?_,?_,?_⟩,?_⟩
  · exact (show G (b * 1) / G b = 1 by rw [mul_one,div_self (hGp b hb).ne'])
  · intro x hx y hy
    exact normalized_dilation hb hGp hscale (mul_pos hb hx) hx hy
  · intro s hs
    exact scale_primitive hb (hGp b hb) (hGint _ (mul_pos hb hs))
  rw [← admissible_congr he] at ha
  obtain ⟨U,Y,h,h0⟩ := ha
  have hμ := factor_pos (p := p) hb hpos
  have hpow : factor g p b ^ p = Scale.H G p b := by
    rw [factor_pow hp hb hpos]
    unfold Scale.H
    rw [he b hb]
  have hr := rescale (initial_of_radial h) h0 hμ hpow
  refine ⟨_,_,hr.entire (fun t ht =>
    div_pos (h.pos _ (div_nonneg ht hμ.le)) hb),?_⟩
  rw [zero_div,h0,div_self hb.ne']

private theorem unit_compact {F : ℕ → ℝ → ℝ}
    (hL : 0 ≤ p - 1 + β) (h : ∀ n, UnitSource (F n) p β q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℝ → ℝ, ContinuousOn G (Ici 0) ∧
      MonotoneOn G (Ici 0) ∧ SourceLip G ∧ (∀ x > 0, 0 < G x) ∧
      ∀ x > 0, Tendsto (fun n => F (φ n) x) atTop (𝓝 (G x)) := by
  have hn (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F n x := by
    rcases hx.eq_or_lt with e | hlt
    · subst x
      exact ge_of_tendsto (((h n).cont 0 le_rfl).mono Ioi_subset_Ici_self)
        (eventually_mem_nhdsWithin.mono (fun y hy => ((h n).pos y hy).le))
    exact ((h n).pos x hlt).le
  let A (x : ℝ) := (max x 1) ^ (p - 1 + β)
  have hbound (n : ℕ) (x : ℝ) (hx : 0 < x) : F n x ≤ A x := by
    have h1 := le_max_right x (1 : ℝ)
    have hh := (h n).growth 1 zero_lt_one (max x 1) h1
    rw [(h n).one,div_one,div_one] at hh
    exact ((h n).mono hx.le (zero_le_one.trans h1) (le_max_left x 1)).trans hh
  have hl (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) :
      ∃ M ≥ 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a c, ∀ y ∈ Icc a c,
        |F n x - F n y| ≤ M * |x - y| := by
    have hA : 0 ≤ A c := Real.rpow_nonneg (zero_le_one.trans (le_max_right c 1)) _
    refine ⟨A c * ((p - 1 + β) / a),mul_nonneg hA (div_nonneg hL ha.le),?_⟩
    apply Eventually.of_forall
    intro n
    have hxy (x : ℝ) (hx : x ∈ Icc a c) (y : ℝ) (hy : y ∈ Icc a c) (he : x ≤ y) :
        |F n y - F n x| ≤ A c * ((p - 1 + β) / a) * |y - x| := by
      have hx' := ha.trans_le hx.1
      have hy' := ha.trans_le hy.1
      rw [abs_of_nonneg (sub_nonneg.mpr ((h n).mono hx'.le hy'.le he)),
        abs_of_nonneg (sub_nonneg.mpr he)]
      exact ratio_lip_aux hL ha hx.1 he ((h n).pos y hy')
        (((h n).mono hy'.le (ha.trans_le hac).le hy.2).trans (hbound n c (ha.trans_le hac)))
        ((h n).pos x hx') ((h n).growth x hx' y he)
    intro x hx y hy
    rcases le_total x y with hle | hle
    · rw [abs_sub_comm, abs_sub_comm x]
      exact hxy x hx y hy hle
    exact hxy y hy x hx hle
  obtain ⟨φ,hφ,G,hc,hm,hg,hlim⟩ := compact_source F (fun n => (h n).mono) hn
    (fun x hx => ⟨A x,Eventually.of_forall (fun n => hbound n x hx)⟩) hl
  refine ⟨φ,hφ,G,hc,hm,hg,?_,hlim⟩
  have h1 : G 1 = 1 := tendsto_nhds_unique (hlim 1 zero_lt_one)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (h (φ n)).one.symm)))
  intro x hx
  rcases le_total 1 x with hle | hle
  · exact (show 0 < G 1 by rw [h1]; exact zero_lt_one).trans_le (hm zero_le_one hx.le hle)
  have hp' := Real.rpow_pos_of_pos (one_div_pos.mpr hx) (p - 1 + β)
  refine (one_div_pos.mpr hp').trans_le (ge_of_tendsto (hlim x hx) ?_)
  apply Eventually.of_forall
  intro n
  have he := (h (φ n)).growth x hx 1 hle
  rw [(h (φ n)).one] at he
  exact (div_le_iff₀ hp').mpr (by
    rw [mul_comm]; exact (div_le_iff₀ ((h (φ n)).pos x hx)).mp he)

private theorem unit_limit_subcritical {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hβ : 0 < β) (hq : β < q - p) (h : ∀ n, UnitSource (F n) p β q)
    (hG : ∀ x > 0, 0 < G x)
    (ht : ∀ x > 0, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Subcritical G p q 0 := by
  constructor
  · intro s hs
    have hi := positive_integral_limit (fun n => (h n).cont) (fun n => (h n).mono)
      (fun n => (h n).pos) ht hs
    exact le_of_tendsto_of_tendsto' ((ht s hs).const_mul s) (hi.const_mul q)
      (fun n => (h n).integral s hs)
  refine ⟨β,1,hβ,hq,le_rfl,?_⟩
  intro s t hs hst
  have ht' := hs.trans_le hst
  have hbound : G t / G s ≤ (t / s) ^ (p - 1 + β) :=
    le_of_tendsto ((ht t ht').div (ht s hs) (hG s hs).ne')
      (Eventually.of_forall (fun n => (h n).growth s hs t hst))
  have hts := div_pos ht' hs
  unfold Scale.H
  rw [one_mul,div_div_div_comm,← Real.div_rpow ht'.le hs.le,
    div_le_iff₀ (Real.rpow_pos_of_pos hts _), ← Real.rpow_add hts, add_comm β]
  exact hbound

/-- After normalization to height one, arbitrarily small curvature would
give a flat limiting profile, in contradiction to finite crossing. -/
private theorem unit_curvature_bound
    (hm : 0 < m) (hp : 1 < p) (hβ : 0 < β)
    (hq : β < ((m:ℝ)+1)*p/((m:ℝ)+1-p) - p) :
    ∃ C > 0, ∀ F : ℝ → ℝ, UnitSource F p β (((m:ℝ)+1)*p/((m:ℝ)+1-p)) →
      ∀ k > 0, 1 ∈ admissible m p F k → 1 ≤ C * k := by
  by_contra! hbad
  choose F hF k' hk ha hsmall using fun n : ℕ => hbad ((n:ℝ) + 1) (by positivity)
  have hlim : Tendsto k' atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hk n).le) ?_
    intro n
    exact (le_div_iff₀ (by positivity : 0 < (n:ℝ) + 1)).mpr
      (by rw [mul_comm]; exact (hsmall n).le)
  have hL := (add_pos (sub_pos.mpr hp) hβ).le
  obtain ⟨φ,hφ,G,hc,hmon,hl,hpos,ht⟩ := unit_compact hL hF
  have hsub := unit_limit_subcritical (F := F ∘ φ) hβ hq (fun n => hF (φ n)) hpos ht
  let d := Problem.ofData 0 1 G hm hp le_rfl zero_lt_one hc hpos hmon
  have h0 : InitialBranch m p id G d.U d.Y := by
    have hh : InitialBranch m p (weight 0) G d.U d.Y := d.branch
    rwa [weight_flat] at hh
  obtain ⟨R,hR,hz,hU,_⟩ := h0.lemma_3_4 hc (fun _ => hsub.1) (fun _ => hsub.2)
  let D (n : ℕ) := Problem.ofData (k' (φ n)) 1 (F (φ n)) hm hp (hk _).le
    zero_lt_one (hF _).cont (hF _).pos (hF _).mono
  have hcD : Problem.Converges D d :=
    ⟨hlim.comp hφ.tendsto_atTop,tendsto_const_nhds,ht⟩
  obtain ⟨ρ,_,hzero⟩ := hcD.crossing hl hR hz hU
  obtain ⟨n,hn,he,_⟩ := hzero.exists
  have hpositive := admissible_profile (d := D n) (hF (φ n)).lip (ha (φ n))
  exact (hpositive _ hn.le).ne' he

/-- The constant is chosen before the source, the central value and the
curvature. No curvature estimate for nonradial solutions is used. -/
theorem uniform_radial_bound
    (hm : 0 < m) (hp : 1 < p) (hβ : 0 < β)
    (hq : β < ((m:ℝ)+1)*p/((m:ℝ)+1-p) - p) :
    ∃ C > 0, ∀ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Ioi 0) → (∀ s > 0, 0 < g s) →
      MonotoneOn g (Ioi 0) → (∀ s > 0, s * deriv g s ≤ (p - 1 + β) * g s) →
      ∀ k > 0, ∀ b ∈ admissible m p g k, Scale.H g p b ^ (1 / p) ≤ C * k := by
  obtain ⟨C,hC,hbound⟩ := unit_curvature_bound hm hp hβ hq
  refine ⟨C,hC,?_⟩
  intro g hg hpos hmon hd k hk b ha
  obtain ⟨F,hF,h1⟩ := unit_source_of_admissible hp hq hg hpos hmon hd ha
  have hμ := factor_pos (p := p) (admissible_pos ha) hpos
  have hle := hbound F hF _ (div_pos hk hμ) h1
  rw [← mul_div_assoc, le_div_iff₀ hμ, one_mul] at hle
  simpa only [factor,one_div] using hle

/-- Radial conclusion of Corollary 4.1. The upper endpoint is strictly
below B and coincides with the untruncated maximum for the extended source. -/
theorem corollary_4_1_radial
    (hm : 0 < m) (hp : 1 < p) (hβ : 0 < β)
    (hq : β < ((m:ℝ)+1)*p/((m:ℝ)+1-p) - p) :
    ∃ C > 0, ∀ B B' : ℝ, 0 < B → B < B' → ∀ f : ℝ → ℝ,
      ContDiffOn ℝ 2 f (Ioi 0) → (∀ s > 0, 0 < f s) →
      Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 0) →
      (∀ s ∈ Ioo 0 B', 0 ≤ s * deriv (Scale.H f p) s ∧
        s * deriv (Scale.H f p) s ≤ β * Scale.H f p s) →
      ∀ k > 0, C * k < Scale.H f p B ^ (1 / p) →
      ∃ b : ℝ, 0 < b ∧ b < B ∧ IsGreatest (admissibleBelow m p B f k) b ∧
        ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Ioi 0) ∧ (∀ s > 0, 0 < g s) ∧
          MonotoneOn g (Ioi 0) ∧ EqOn g f (Ioc 0 B) ∧
          admissibleBelow m p B f k = admissible m p g k ∧
          IsGreatest (admissible m p g k) b := by
  obtain ⟨C,hC,hbound⟩ := uniform_radial_bound hm hp hβ hq
  refine ⟨C,hC,?_⟩
  intro B B' hB hBB f hf hpos hz hel k hk hsmall
  obtain ⟨g,hg,hgp,hgm,he,h0,_,hd,hg',_,_⟩ :=
    source_extension hp hB hBB hβ hf hpos hz hel
  have hlt (b : ℝ) (hb : b ∈ admissible m p g k) : b < B :=
    height_lt_of_bound hp hB hg hgp he (fun x hx => (hd x hx).1)
      (hbound g hg hgp hgm hg' k hk b hb) hsmall
  have heq : admissible m p g k ∩ Iic B = admissible m p g k :=
    inter_eq_left.mpr (fun b hb => (hlt b hb).le)
  have hmax := greatest_in_cut hm hp hk hB hg hgp hgm h0
  rw [heq] at hmax
  have hset := (admissibleBelow_eq m p k hg.continuousOn hgp hgm he).trans heq
  exact ⟨_,admissible_pos hmax.1,hlt _ hmax.1,by rw [hset]; exact hmax,
    g,hg,hgp,hgm,he,hset,hmax⟩

end PLaplace.HeightExtension
