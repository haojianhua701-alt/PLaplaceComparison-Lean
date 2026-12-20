module

public import PLaplaceComparison.Weights
public import PLaplaceComparison.Bochner

@[expose] public section

/-!
# Polar density comparison before the cut time

The scalar comparison only uses a right derivative at zero. The geometric
calculation below starts with the first variation of the polar density and
the matrix Riccati equation in a parallel orthonormal frame.
-/

namespace PLaplace.Polar
open Set Filter Topology Existence Flux

variable {K R : ℝ} {J : ℝ → ℝ}

theorem model_deriv (hk : 0 ≤ K) (t : ℝ) :
    HasDerivAt (weight K) (C K t) t := by
  rcases hk.eq_or_lt with he | hp
  · rw [← he,weight_flat]
    simpa [C] using hasDerivAt_id t
  rw [weight_hyperbolic hp]
  exact s_deriv hp t

theorem model_second (hk : 0 ≤ K) (t : ℝ) :
    HasDerivAt (C K) (K ^ 2 * weight K t) t := by
  rcases hk.eq_or_lt with he | hp
  · rw [← he]
    have hC : C 0 = fun _ => 1 := by funext s; simp [C]
    rw [hC]
    simpa using hasDerivAt_const t (1 : ℝ)
  rw [weight_hyperbolic hp]
  exact c_deriv hp t

private theorem pole_limit (h0 : J 0 = 0) (h1 : HasDerivWithinAt J 1 (Ici 0) 0) :
    Tendsto (fun t => J t / t) (𝓝[>] 0) (𝓝 1) := by
  have h := (hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl _)).mp h1.Ioi_of_Ici
  exact h.congr' (Eventually.of_forall (fun t => by rw [slope_def_field,h0,sub_zero,sub_zero]))

theorem quotient_limit (hk : 0 ≤ K) (h0 : J 0 = 0)
    (h1 : HasDerivWithinAt J 1 (Ici 0) 0) :
    Tendsto (fun t => J t / weight K t) (𝓝[>] 0) (𝓝 1) := by
  have hw : HasDerivAt (weight K) 1 0 := by
    simpa only [C,mul_zero,Real.cosh_zero] using model_deriv hk 0
  have ht := (pole_limit h0 h1).div (pole_limit (weight_zero K) hw.hasDerivWithinAt) one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact div_div_div_cancel_right₀ (show 0 < t from ht').ne' (J t) (weight K t)

/-- The Wronskian is nonincreasing on the open interval. A mean-value
point between zero and x controls it at every radius greater than x.
Thus no continuity of the second derivative at the pole is required. -/
theorem wronskian_nonpos (hk : 0 ≤ K) (h0 : J 0 = 0)
    (h1 : HasDerivWithinAt J 1 (Ici 0) 0)
    (hpos : ∀ t ∈ Ioo 0 R, 0 ≤ J t)
    (hd : ∀ t ∈ Ioo 0 R, DifferentiableAt ℝ J t)
    (hdd : ∀ t ∈ Ioo 0 R, DifferentiableAt ℝ (deriv J) t)
    (hineq : ∀ t ∈ Ioo 0 R, deriv (deriv J) t ≤ K ^ 2 * J t) :
    ∀ t ∈ Ioo 0 R, deriv J t * weight K t ≤ J t * C K t := by
  let W (t : ℝ) := deriv J t * weight K t - J t * C K t
  have hW (t : ℝ) (ht : t ∈ Ioo 0 R) :
      HasDerivAt W ((deriv (deriv J) t - K ^ 2 * J t) * weight K t) t := by
    have h := ((hdd t ht).hasDerivAt.fun_mul (model_deriv hk t)).fun_sub
      ((hd t ht).hasDerivAt.fun_mul (model_second hk t))
    exact h.congr_deriv (by ring)
  have hm : AntitoneOn W (Ioo 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun t ht => (hW t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hW t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : t ∈ Ioo 0 R := interior_subset ht
    rw [(hW t ht').deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq t ht'))
      (weight_pos K hk t ht'.1).le
  have hc : ContinuousOn J (Ico 0 R) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hp
    · subst t
      exact h1.continuousWithinAt.mono Ico_subset_Ici_self
    exact (hd t ⟨hp,ht.2⟩).continuousAt.continuousWithinAt
  have hw : Tendsto (weight K) (𝓝[>] 0) (𝓝 0) := by
    have hw0 : Tendsto (weight K) (𝓝[>] 0) (𝓝 (weight K 0)) :=
      ((weight_cont K).tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [weight_zero] at hw0
  have hlim := (pole_limit h0 h1).mul hw
  rw [mul_zero] at hlim
  intro t ht
  apply sub_nonpos.mp
  change W t ≤ 0
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT ht.1] with x hx
  have hxR := hx.2.trans ht.2
  have hsub : Icc 0 x ⊆ Ico 0 R := fun _ hs => ⟨hs.1,hs.2.trans_lt hxR⟩
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope J (deriv J) hx.1 (hc.mono hsub)
    (fun u hu => (hd u ⟨hu.1,hu.2.trans hxR⟩).hasDerivAt)
  rw [h0,sub_zero,sub_zero] at he
  have hsR : s ∈ Ioo 0 R := ⟨hs.1,hs.2.trans hxR⟩
  calc
    W t ≤ W s := hm hsR ht (hs.2.trans hx.2).le
    _ ≤ deriv J s * weight K s := sub_le_self _ (mul_nonneg (hpos s hsR) (c_pos K s).le)
    _ = J x / x * weight K s := by rw [he]
    _ ≤ J x / x * weight K x :=
      mul_le_mul_of_nonneg_left ((weight_strictMono K hk) hs.2).le
        (div_nonneg (hpos x ⟨hx.1,hxR⟩) hx.1.le)

/-- Scalar comparison on a ray up to but excluding R, including K = 0. -/
theorem jacobi_comparison (hk : 0 ≤ K) (h0 : J 0 = 0)
    (h1 : HasDerivWithinAt J 1 (Ici 0) 0)
    (hpos : ∀ t ∈ Ioo 0 R, 0 ≤ J t)
    (hd : ∀ t ∈ Ioo 0 R, DifferentiableAt ℝ J t)
    (hdd : ∀ t ∈ Ioo 0 R, DifferentiableAt ℝ (deriv J) t)
    (hineq : ∀ t ∈ Ioo 0 R, deriv (deriv J) t ≤ K ^ 2 * J t) :
    AntitoneOn (fun t => J t / weight K t) (Ioo 0 R) ∧
      ∀ t ∈ Ico 0 R, J t ≤ weight K t := by
  have hw := wronskian_nonpos hk h0 h1 hpos hd hdd hineq
  have hq (t : ℝ) (ht : t ∈ Ioo 0 R) :=
    (hd t ht).hasDerivAt.fun_div (model_deriv hk t) (weight_pos K hk t ht.1).ne'
  have hm : AntitoneOn (fun t => J t / weight K t) (Ioo 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · exact fun t ht => (hq t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hq t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' := interior_subset ht
    rw [(hq t ht').deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw t ht')) (sq_nonneg _)
  refine ⟨hm,?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    rw [h0,weight_zero]
  apply (div_le_one (weight_pos K hk t hp)).mp
  apply ge_of_tendsto (quotient_limit hk h0 h1)
  filter_upwards [Ioo_mem_nhdsGT hp] with x hx
  exact hm ⟨hx.1,hx.2.trans ht.2⟩ ⟨hp,ht.2⟩ hx.2.le

variable {m : ℕ} {D : ℝ → ℝ} {A Q : ℝ → Fin m → Fin m → ℝ}

/-- Taking the trace of the matrix Riccati identity for a symmetric shape operator. -/
theorem riccati_trace {t : ℝ}
    (hsym : ∀ i j, A t i j = A t j i)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j)
      (-(∑ l, A t i l * A t l j) - Q t i j) t) :
    HasDerivAt (fun s => Bochner.tr (A s))
      (-Bochner.energy (A t) - Bochner.tr (Q t)) t := by
  have hd (i : Fin m) : HasDerivAt (fun s => A s i i)
      (-(∑ j, A t i j ^ 2) - Q t i i) t := by
    have he : (∑ j, A t i j * A t j i) = ∑ j, A t i j ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hsym j i, sq]
    simpa only [he] using hA i i
  unfold Bochner.tr Bochner.energy
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i s => A s i i) (fun i _ => hd i)

/-- The first variation J' = (tr A / m) J and matrix Riccati imply the
Jacobi differential inequality. No scalar second derivative bound is assumed. -/
theorem second_of_riccati (hm : 0 < m)
    (hpos : ∀ t ∈ Ioo 0 R, 0 ≤ J t)
    (hd : ∀ t ∈ Ioo 0 R, HasDerivAt J (Bochner.tr (A t) / (m : ℝ) * J t) t)
    (hsym : ∀ t ∈ Ioo 0 R, ∀ i j, A t i j = A t j i)
    (hA : ∀ t ∈ Ioo 0 R, ∀ i j, HasDerivAt (fun s => A s i j)
      (-(∑ l, A t i l * A t l j) - Q t i j) t)
    (hric : ∀ t ∈ Ioo 0 R, -(m : ℝ) * K ^ 2 ≤ Bochner.tr (Q t)) :
    ∀ t ∈ Ioo 0 R, DifferentiableAt ℝ (deriv J) t ∧
      deriv (deriv J) t ≤ K ^ 2 * J t := by
  intro t ht
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have : NeZero m := ⟨hm.ne'⟩
  have htr : Bochner.tr (A t) ^ 2 / (m : ℝ) ≤ Bochner.energy (A t) := by
    simpa only [Fintype.card_fin] using Bochner.trace_bound (A t)
  have hineq : (-Bochner.energy (A t) - Bochner.tr (Q t)) / (m : ℝ) +
      (Bochner.tr (A t) / (m : ℝ)) ^ 2 ≤ K ^ 2 := by
    rw [div_pow, sq (m : ℝ), div_mul_eq_div_div, ← add_div]
    apply (div_le_iff₀ hm').mpr
    linarith only [htr,hric t ht]
  have heq : deriv J =ᶠ[𝓝 t] fun s => Bochner.tr (A s) / (m : ℝ) * J s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hd s hs).deriv
  have htrace := riccati_trace (hsym t ht) (hA t ht)
  have hdd := ((htrace.div_const (m : ℝ)).fun_mul (hd t ht)).congr_of_eventuallyEq heq
  refine ⟨hdd.differentiableAt,?_⟩
  rw [hdd.deriv]
  calc
    _ = ((-Bochner.energy (A t) - Bochner.tr (Q t)) / (m : ℝ) +
        (Bochner.tr (A t) / (m : ℝ)) ^ 2) * J t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hineq (hpos t ht)

/-- The leading term D(t) ~ t^m at the pole normalizes the m-th root.
The polar density itself need not have a nonzero derivative at zero. -/
theorem density_root_initial (hm : 0 < m) (h0 : D 0 = 0)
    (hlim : Tendsto (fun t => D t / t ^ m) (𝓝[>] 0) (𝓝 1))
    (hpos : ∀ t ∈ Ioo 0 R, 0 < D t) (hR : 0 < R) :
    HasDerivWithinAt (fun s => D s ^ ((m : ℝ)⁻¹)) 1 (Ici 0) 0 := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hl := hlim.rpow_const (p := (m : ℝ)⁻¹) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hl
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl _)).mpr
  apply hl.congr'
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  rw [slope_def_field, h0, Real.zero_rpow (inv_pos.mpr hm').ne',sub_zero,sub_zero,
    Real.div_rpow (hpos t ht).le (pow_nonneg ht.1.le m),
    Real.pow_rpow_inv_natCast ht.1.le hm.ne']

/-- Comparison for the full, unrooted polar density D. Here A is the shape
operator in a parallel frame and Q is the radial curvature operator. -/
theorem density_comparison (hm : 0 < m) (hk : 0 ≤ K) (h0 : D 0 = 0)
    (hlim : Tendsto (fun t => D t / t ^ m) (𝓝[>] 0) (𝓝 1))
    (hpos : ∀ t ∈ Ioo 0 R, 0 < D t)
    (hd : ∀ t ∈ Ioo 0 R, HasDerivAt D (Bochner.tr (A t) * D t) t)
    (hsym : ∀ t ∈ Ioo 0 R, ∀ i j, A t i j = A t j i)
    (hA : ∀ t ∈ Ioo 0 R, ∀ i j, HasDerivAt (fun s => A s i j)
      (-(∑ l, A t i l * A t l j) - Q t i j) t)
    (hric : ∀ t ∈ Ioo 0 R, -(m : ℝ) * K ^ 2 ≤ Bochner.tr (Q t)) :
    AntitoneOn (fun t => D t / (weight K t) ^ m) (Ioo 0 R) ∧
      ∀ t ∈ Ico 0 R, D t ≤ (weight K t) ^ m := by
  by_cases hR : 0 < R
  · let J (s : ℝ) := D s ^ ((m : ℝ)⁻¹)
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hJ0 : J 0 = 0 := by unfold J; rw [h0,Real.zero_rpow (inv_pos.mpr hm').ne']
    have hJ1 := density_root_initial hm h0 hlim hpos hR
    have hJ (t : ℝ) (ht : t ∈ Ioo 0 R) : 0 ≤ J t := Real.rpow_nonneg (hpos t ht).le _
    have hJd (t : ℝ) (ht : t ∈ Ioo 0 R) :
        HasDerivAt J (Bochner.tr (A t) / (m : ℝ) * J t) t := by
      have ht' := hpos t ht
      refine ((hd t ht).rpow_const (p := (m : ℝ)⁻¹) (Or.inl ht'.ne')).congr_deriv ?_
      unfold J
      rw [Real.rpow_sub_one ht'.ne']
      field_simp
    have hJdd := second_of_riccati hm hJ hJd hsym hA hric
    obtain ⟨hmono,hbound⟩ := jacobi_comparison hk hJ0 hJ1 hJ
      (fun t ht => (hJd t ht).differentiableAt)
      (fun t ht => (hJdd t ht).1) (fun t ht => (hJdd t ht).2)
    have hpow (t : ℝ) (ht : t ∈ Ioo 0 R) : J t ^ m = D t :=
      Real.rpow_inv_natCast_pow (hpos t ht).le hm.ne'
    constructor
    · intro s hs t ht hst
      have hh := pow_le_pow_left₀
        (div_nonneg (hJ t ht) (weight_pos K hk t ht.1).le) (hmono hs ht hst) m
      rwa [div_pow,div_pow,hpow t ht,hpow s hs] at hh
    intro t ht
    rcases ht.1.eq_or_lt with he | hp
    · subst t
      rw [h0,weight_zero,zero_pow hm.ne']
    rw [← hpow t ⟨hp,ht.2⟩]
    exact pow_le_pow_left₀ (hJ t ⟨hp,ht.2⟩) (hbound t ht) m
  exact ⟨fun _ hs => (hR (hs.1.trans hs.2)).elim,
    fun _ ht => (hR (ht.1.trans_lt ht.2)).elim⟩

end PLaplace.Polar
