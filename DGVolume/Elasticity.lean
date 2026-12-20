module

public import PLaplaceApplications

@[expose] public section

/-!
# Elasticity of a radial source

The hypotheses concern the positive half-line only. The primitive is
the actual integral of the source, regardless of the value assigned at
zero. Freezing the elasticity at the upper endpoint of an interval
avoids taking any derivative of the elasticity itself.
-/

noncomputable section
namespace PLaplace.Phase
open Set Filter Topology Existence

def elasticity (f : ℝ → ℝ) (p s : ℝ) : ℝ :=
  s * deriv (Scale.H f p) s / Scale.H f p s

variable {f : ℝ → ℝ} {p : ℝ}

private theorem normalized_pos (p : ℝ) (hpos : ∀ s > 0, 0 < f s) {s : ℝ} (hs : 0 < s) :
    0 < Scale.H f p s :=
  div_pos (hpos _ hs) (Real.rpow_pos_of_pos hs _)

private theorem normalized_deriv (p : ℝ) (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Scale.H f p)
      ((deriv f s * s^(p-1) - f s * ((p-1) * s^(p-1-1))) / (s^(p-1))^2) s :=
  ((hf.differentiableOn (by norm_num)).differentiableAt
    (isOpen_Ioi.mem_nhds hs)).hasDerivAt.div
      (Real.hasDerivAt_rpow_const (Or.inl hs.ne')) (Real.rpow_pos_of_pos hs _).ne'

theorem elasticity_product (p : ℝ) (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => t * f t) ((p + elasticity f p s) * f s) s := by
  have hd := (hf.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hs)
  refine ((hasDerivAt_id' s).fun_mul hd.hasDerivAt).congr_deriv ?_
  rw [elasticity, (normalized_deriv p hf hs).deriv, Scale.H, Real.rpow_sub_one hs.ne' (p-1)]
  have hfs := hpos _ hs
  have hpow := Real.rpow_pos_of_pos hs (p-1)
  field_simp
  ring

theorem elasticity_strictMono (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (he : ∀ s > 0, 0 < elasticity f p s) :
    StrictMonoOn (Scale.H f p) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ hs => (normalized_deriv p hf hs).continuousAt.continuousWithinAt
  intro s hs
  have hs' : 0 < s := interior_subset hs
  have hmul := (div_pos_iff_of_pos_right (normalized_pos p hpos hs')).mp (he s hs')
  exact pos_of_mul_pos_right hmul hs'.le

/-- The normalized source is at most a positive power at the origin.
In particular, its right limit is forced to be zero. -/
theorem elasticity_zero (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (he : ∀ s > 0, 0 < elasticity f p s)
    (hem : AntitoneOn (elasticity f p) (Ioi 0)) :
    Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 0) := by
  let c := elasticity f p 1
  have hc : 0 < c := he _ zero_lt_one
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t => Scale.H f p t / t^c)
        ((deriv (Scale.H f p) s * s^c - Scale.H f p s * (c * s^(c-1))) / (s^c)^2) s :=
    (normalized_deriv p hf hs).differentiableAt.hasDerivAt.div
      (Real.hasDerivAt_rpow_const (Or.inl hs.ne')) (Real.rpow_pos_of_pos hs _).ne'
  have hmono : MonotoneOn (fun s => Scale.H f p s / s^c) (Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun _ hs => (hd _ hs.1).continuousAt.continuousWithinAt
    · exact fun _ hs => (hd _ (interior_subset hs).1).differentiableAt.differentiableWithinAt
    intro s hs
    have hs' : s ∈ Ioc (0:ℝ) 1 := interior_subset hs
    have hl : c * Scale.H f p s ≤ s * deriv (Scale.H f p) s :=
      (le_div_iff₀ (normalized_pos p hpos hs'.1)).mp (hem hs'.1 zero_lt_one hs'.2)
    rw [(hd s hs'.1).deriv]
    apply div_nonneg _ (sq_nonneg _)
    apply sub_nonneg.mpr
    calc
      _ = c * Scale.H f p s * s^(c-1) := by ring
      _ ≤ s * deriv (Scale.H f p) s * s^(c-1) :=
        mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hs'.1.le _)
      _ = _ := by rw [Real.rpow_sub_one hs'.1.ne']; field_simp [hs'.1.ne']
  have hlim : Tendsto (fun s : ℝ => Scale.H f p 1 * s^c) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℝ => Scale.H f p 1 * s^c) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hc.le))
    simpa only [Real.zero_rpow hc.ne', mul_zero] using (h.continuousWithinAt (s := Ioi 0)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (normalized_pos p hpos hs).le
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with s hs hs1
  have hs' : 0 < s := hs
  have hs1' : s ≤ 1 := le_of_lt hs1
  have hle := hmono ⟨hs', hs1'⟩ ⟨zero_lt_one, le_rfl⟩ hs1'
  dsimp only at hle
  rw [Real.one_rpow, div_one, div_le_iff₀ (Real.rpow_pos_of_pos hs' c)] at hle
  exact hle

/-- Integral and derivative data for a source specified only at positive heights. -/
theorem source_integral (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (hm : MonotoneOn f (Ioi 0)) :
    ContinuousOn (fun s => ∫ t in (0:ℝ)..s, f t) (Ici 0) ∧
      (∀ s > 0, HasDerivAt (fun x => ∫ t in (0:ℝ)..x, f t) (f s) s) ∧
      ∀ s > 0, 0 < ∫ t in (0:ℝ)..s, f t := by
  let J := fun s => ∫ t in (0:ℝ)..s, f t
  obtain ⟨g,hgc,_,heg,hint⟩ := positive_extension hpos hm hf.continuousOn
  have heq : EqOn J (fun s => ∫ t in (0:ℝ)..s, g t) (Ici 0) := by
    intro s hs
    rcases (show 0 ≤ s from hs).eq_or_lt with hs | hs
    · subst s
      simp [J]
    exact (hint s hs).symm
  obtain ⟨hc,hd⟩ := integral_from_zero hgc
  have hJ : ContinuousOn J (Ici 0) := hc.congr heq
  have hJ0 : J 0 = 0 := by simp [J]
  have dJ (s : ℝ) (hs : 0 < s) : HasDerivAt J (f s) s := by
    rw [← heg s hs]
    exact (hd s hs).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (Ici_mem_nhds hs))
  have hJpos (s : ℝ) (hs : 0 < s) : 0 < J s := by
    obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope J f hs (hJ.mono Icc_subset_Ici_self)
      (fun t ht => dJ t ht.1)
    rw [hJ0, sub_zero, sub_zero, eq_div_iff hs.ne'] at hx'
    rw [← hx']
    exact mul_pos (hpos _ hx.1) hs
  exact ⟨hJ, dJ, hJpos⟩

/-- At each positive height s the ratio s f(s)/J(s) dominates p + e(s).
Its derivative is consequently nonpositive. -/
theorem elasticity_primitive (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (hm : MonotoneOn f (Ioi 0))
    (hem : AntitoneOn (elasticity f p) (Ioi 0)) :
    (∀ s > 0, p + elasticity f p s ≤ s * f s / (∫ t in (0:ℝ)..s, f t)) ∧
      AntitoneOn (fun s => s * f s / (∫ t in (0:ℝ)..s, f t)) (Ioi 0) := by
  let J := fun s => ∫ t in (0:ℝ)..s, f t
  obtain ⟨g,hgc,_,heg,_⟩ := positive_extension hpos hm hf.continuousOn
  have hF : ContinuousOn (fun t => t * f t) (Ici 0) := by
    apply (continuousOn_id.mul hgc).congr
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with ht | ht
    · subst t
      simp
    · simp [heg t ht]
  obtain ⟨hJ,dJ,hJpos⟩ := source_integral hf hpos hm
  have hJ0 : J 0 = 0 := by simp [J]
  change ContinuousOn J (Ici 0) at hJ
  change ∀ s > 0, HasDerivAt J (f s) s at dJ
  change ∀ s > 0, 0 < J s at hJpos
  have hbound (s : ℝ) (hs : 0 < s) : (p + elasticity f p s) * J s ≤ s * f s := by
    let c := p + elasticity f p s
    have hder (x : ℝ) (hx : 0 < x) :=
      (elasticity_product p hf hpos hx).fun_sub ((dJ x hx).const_mul c)
    have hmono : MonotoneOn (fun x => x * f x - c * J x) (Icc 0 s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact (hF.sub (continuousOn_const.mul hJ)).mono Icc_subset_Ici_self
      · rw [interior_Icc]
        exact fun x hx => (hder x hx.1).differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro x hx
      rw [(hder x hx.1).deriv, sub_nonneg]
      exact mul_le_mul_of_nonneg_right (add_le_add_right (hem hx.1 hs hx.2.le) _)
        (hpos _ hx.1).le
    have hle := hmono (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs.le
    simpa only [c, hJ0, zero_mul, mul_zero, sub_zero, sub_nonneg] using hle
  refine ⟨fun s hs => (le_div_iff₀ (hJpos _ hs)).mpr (hbound _ hs), ?_⟩
  have dR (s : ℝ) (hs : 0 < s) := (elasticity_product p hf hpos hs).fun_div
    (dJ s hs) (hJpos s hs).ne'
  change AntitoneOn (fun s => s * f s / J s) (Ioi 0)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ hs => (dR _ hs).continuousAt.continuousWithinAt
  · exact fun _ hs => (dR _ (interior_subset hs)).differentiableAt.differentiableWithinAt
  intro s hs
  have hs' : 0 < s := interior_subset hs
  rw [(dR _ hs').deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply sub_nonpos.mpr
  rw [mul_right_comm (p + elasticity f p s)]
  exact mul_le_mul_of_nonneg_right (hbound _ hs') (hpos s hs').le

theorem elasticity_source (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hpos : ∀ s > 0, 0 < f s) (hm : MonotoneOn f (Ioi 0))
    (he : ∀ s > 0, 0 < elasticity f p s) (hem : AntitoneOn (elasticity f p) (Ioi 0)) :
    StrictMonoOn (Scale.H f p) (Ioi 0) ∧ Tendsto (Scale.H f p) (𝓝[>] 0) (𝓝 0) ∧
      (∀ s > 0, p < s * f s / (∫ t in (0:ℝ)..s, f t)) ∧
      AntitoneOn (fun s => s * f s / (∫ t in (0:ℝ)..s, f t)) (Ioi 0) := by
  obtain ⟨hb,ha⟩ := elasticity_primitive hf hpos hm hem
  exact ⟨elasticity_strictMono hf hpos he, elasticity_zero hf hpos he hem,
    fun s hs => (lt_add_of_pos_right p (he s hs)).trans_le (hb s hs), ha⟩

end PLaplace.Phase
