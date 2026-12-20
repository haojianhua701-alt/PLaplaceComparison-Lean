module

public import PLaplaceApplications

@[expose] public section

/-!
# Two radial branches of the same initial height

Invert each branch only on a short positive segment. If the branch with
larger curvature parameter were at least as fast at each common height,
its inverse radius would be smaller. The two phase derivatives then give
the opposite speed inequality, since both speeds vanish at the pole.
-/

noncomputable section
namespace PLaplace.Phase
open Set Filter Topology Function Flux

variable {m : ℕ} {p K k R : ℝ} {f U Y V Z : ℝ → ℝ}

/-- The Wronskian of the two hyperbolic radii increases from zero. -/
theorem shape_increases (hK : 0 < K) (hk : K < k) {t : ℝ} (ht : 0 < t) :
    C K t / S K t < C k t / S k t := by
  have hk0 := hK.trans hk
  let W := fun r => C k r * S K r - S k r * C K r
  have hd (r : ℝ) : HasDerivAt W ((k^2-K^2) * S k r * S K r) r := by
    have h := ((c_deriv hk0 r).fun_mul (s_deriv hK r)).fun_sub
      ((s_deriv hk0 r).fun_mul (c_deriv hK r))
    exact h.congr_deriv (by ring)
  have hm : StrictMonoOn W (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun r _ => (hd r).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro r hr
    rw [(hd r).deriv]
    exact mul_pos (mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hk hK.le two_ne_zero))
      (s_pos hk0 hr)) (s_pos hK hr)
  have hw := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  have h0 : W 0 = 0 := by simp [W, S]
  rw [h0] at hw
  rw [div_lt_div_iff₀ (s_pos hK ht) (s_pos hk0 ht), mul_comm (C K t)]
  exact sub_pos.mp hw

private theorem segment_inverse (hR : 0 < R) (hc : ContinuousOn U (Icc 0 R))
    (hd : StrictAntiOn U (Icc 0 R)) :
    ∃ r : ℝ → ℝ, r (U 0) = 0 ∧ ContinuousOn r (Icc (U R) (U 0)) ∧
      ∀ s ∈ Icc (U R) (U 0), r s ∈ Icc 0 R ∧ U (r s) = s := by
  let r := invFunOn U (Icc 0 R)
  have hi (s : ℝ) (hs : s ∈ Icc (U R) (U 0)) : r s ∈ Icc 0 R ∧ U (r s) = s :=
    invFunOn_pos (intermediate_value_Icc' hR.le hc hs)
  have hzero := left_mem_Icc.mpr hR.le
  refine ⟨r, hd.injOn (invFunOn_apply_mem hzero) hzero (invFunOn_apply_eq hzero), ?_, hi⟩
  intro s hs
  obtain ⟨hr, he⟩ := hi s hs
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hneg : a < 0
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact hneg.trans_le (hi x hx).1.1
    have ha' : a ∈ Icc 0 R := ⟨le_of_not_gt hneg, ha.le.trans hr.2⟩
    have hsa : s < U a := by simpa only [he] using hd ha' hr ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsa)]
      with x hx hxa
    obtain ⟨ht, het⟩ := hi x hx
    by_contra! hle
    have := hd.antitoneOn ht ha' hle
    rw [het] at this
    exact (not_le_of_gt hxa) this
  · intro a ha
    by_cases hlarge : R < a
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hi x hx).1.2.trans_lt hlarge
    have ha' : a ∈ Icc 0 R := ⟨hr.1.trans ha.le, le_of_not_gt hlarge⟩
    have has : U a < s := by simpa only [he] using hd hr ha' ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds has)]
      with x hx hax
    obtain ⟨ht, het⟩ := hi x hx
    by_contra! hle
    have := hd.antitoneOn ha' ht hle
    rw [het] at this
    exact (not_le_of_gt hax) this

private theorem phase_deriv_of_branch (h : InitialBranch m p (S K) f U Y)
    (hK : 0 < K) {r : ℝ → ℝ} {s : ℝ} (hr : 0 < r s)
    (hu : ∀ x ∈ Icc 0 (r s), 0 < U x) (he : U (r s) = s) (hy : 0 < Y (r s))
    (dr : HasDerivAt r (-Y (r s))⁻¹ s) :
    HasDerivAt (fun x => Y (r x) ^ p)
      (p/(p-1) * (m * (C K (r s) / S K (r s)) * Y (r s) ^ (p-1) - f s)) s := by
  have hp := sub_pos.mpr h.hp
  have hs := s_pos hK hr
  have hz : HasDerivAt (fun t => Y t ^ (p - 1))
      (f (U (r s)) - m * (C K (r s) / S K (r s)) * Y (r s) ^ (p-1)) (r s) := by
    have hq := (h.flux _ hr hu).div (Hyperbolic.area_deriv hK h.hm hr) (pow_pos hs m).ne'
    have hd := hq.congr_of_eventuallyEq (f₁ := fun t => Y t ^ (p-1)) (by
      filter_upwards [lt_mem_nhds hr] with t ht
      exact (mul_div_cancel_left₀ _ (pow_pos (s_pos hK ht) m).ne').symm)
    convert hd using 1
    field_simp
  have hd := (hz.rpow_const (p := p/(p-1))
    (Or.inl (Real.rpow_pos_of_pos hy (p-1)).ne')).comp s dr
  have hexp : (Y (r s) ^ (p-1)) ^ (p/(p-1)-1) = Y (r s) := by
    rw [← Real.rpow_mul hy.le, show (p-1)*(p/(p-1)-1) = 1 by field_simp; ring,
      Real.rpow_one]
  rw [hexp, he] at hd
  have heq : (fun x => Y (r x) ^ p) =ᶠ[𝓝 s]
      (fun x => (Y (r x) ^ (p-1)) ^ (p/(p-1))) := by
    filter_upwards [dr.continuousAt.eventually (lt_mem_nhds hr)] with x hx
    rw [← Real.rpow_mul (h.nonneg _ hx.le), mul_div_cancel₀ _ hp.ne']
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp
  ring

private structure AtHeight (m : ℕ) (p K : ℝ) (f U Y r : ℝ → ℝ) (s : ℝ) : Prop where
  pos : 0 < r s
  branch : ∀ x ∈ Icc 0 (r s), 0 < U x
  height : U (r s) = s
  speed : 0 < Y (r s)
  inverse : HasDerivAt r (-Y (r s))⁻¹ s
  phase : HasDerivAt (fun x => Y (r x) ^ p)
    (p/(p-1) * (m * (C K (r s) / S K (r s)) * Y (r s) ^ (p-1) - f s)) s

private theorem branch_segment (h : InitialBranch m p (S K) f U Y) (hK : 0 < K) :
    ∃ a < U 0, ∃ r : ℝ → ℝ, r (U 0) = 0 ∧ ContinuousOn r (Icc a (U 0)) ∧
      ContinuousOn (fun s => Y (r s) ^ p) (Icc a (U 0)) ∧
      ∀ s ∈ Ioo a (U 0), AtHeight m p K f U Y r s := by
  have hn : U ⁻¹' Ioi 0 ∈ 𝓝[≥] (0:ℝ) := (h.cu 0 le_rfl).tendsto (Ioi_mem_nhds h.initial)
  obtain ⟨R,hR,hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hn
  have hc : ContinuousOn (S K) (Ici 0) :=
    fun x _ => (s_deriv hK x).continuousAt.continuousWithinAt
  have hd := Existence.strict_decrease h hc (fun _ ht => s_pos hK ht)
    (fun _ ht => hu (Ico_subset_Icc_self ht))
  obtain ⟨r,hr0,hrc,hi⟩ := segment_inverse hR (h.cu.mono Icc_subset_Ici_self) hd
  refine ⟨U R, hd (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le) hR, r, hr0, hrc, ?_, ?_⟩
  · exact (h.cy.comp hrc (fun _ hs => (hi _ hs).1.1)).rpow_const
      (fun _ _ => Or.inr (zero_lt_one.trans h.hp).le)
  intro s hs
  obtain ⟨hr,he⟩ := hi _ (Ioo_subset_Icc_self hs)
  have hrp := lt_of_le_of_ne hr.1 (fun hz => hs.2.ne (by rw [← hz] at he; exact he.symm))
  have hx : ∀ x ∈ Icc 0 (r s), 0 < U x := fun _ ht => hu ⟨ht.1, ht.2.trans hr.2⟩
  have hy := h.positive_speed hc (fun _ ht => s_pos hK ht) hrp
    (fun x ht => hx x (Ico_subset_Icc_self ht))
  have dr : HasDerivAt r (-Y (r s))⁻¹ s := by
    apply HasDerivAt.of_local_left_inverse
      (hrc.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self))
      (h.du _ hrp hx) (neg_ne_zero.mpr hy.ne')
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hxs
    exact (hi _ (Ioo_subset_Icc_self hxs)).2
  exact ⟨hrp, hx, he, hy, dr, phase_deriv_of_branch h hK hrp hx he hy dr⟩

/-- On a common interval of heights below the pole, a uniformly larger
speed would force a smaller travel time to every such height. -/
private theorem inverse_order {r t : ℝ → ℝ} {a b : ℝ}
    (hr : ContinuousOn r (Icc a b)) (ht : ContinuousOn t (Icc a b))
    (hr0 : r b = 0) (ht0 : t b = 0)
    (hu : ∀ s ∈ Ioo a b, AtHeight m p K f U Y r s)
    (hv : ∀ s ∈ Ioo a b, AtHeight m p k f V Z t s)
    (hdom : ∀ s ∈ Ioo a b, Y (r s) ≤ Z (t s)) :
    ∀ s ∈ Icc a b, t s ≤ r s := by
  have hm : MonotoneOn (fun s => t s - r s) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (ht.sub hr)
    · rw [interior_Icc]
      exact fun s hs => ((hv s hs).inverse.fun_sub (hu s hs).inverse).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    rw [((hv s hs).inverse.sub (hu s hs).inverse).deriv, sub_nonneg, inv_neg, inv_neg]
    exact neg_le_neg (inv_anti₀ (hu s hs).speed (hdom s hs))
  intro s hs
  have h := hm hs (right_mem_Icc.mpr (hs.1.trans hs.2)) hs.2
  simpa only [ht0, hr0, sub_zero, sub_nonpos] using h

/-- The reversed inequality occurs arbitrarily close to the initial
height. No continuation or decay of either branch is required. -/
theorem equal_pole_near (hU : InitialBranch m p (S K) f U Y)
    (hV : InitialBranch m p (S k) f V Z) (hK : 0 < K) (hk : K < k)
    (h0 : U 0 = V 0) {a : ℝ} (ha : a < U 0) :
    ∃ r > 0, ∃ t > 0, (∀ x ∈ Icc 0 r, 0 < U x) ∧ (∀ x ∈ Icc 0 t, 0 < V x) ∧
      U r = V t ∧ Z t < Y r ∧ a < U r := by
  obtain ⟨b,hb,r,hr0,hr,hy,hu⟩ := branch_segment hU hK
  have h := branch_segment hV (hK.trans hk)
  rw [← h0] at h
  obtain ⟨c,hc,t,ht0,ht,hz,hv⟩ := h
  let d := max a (max b c)
  have hd : d < U 0 := max_lt ha (max_lt hb hc)
  have hbd : b ≤ d := (le_max_left b c).trans (le_max_right _ _)
  have hcd : c ≤ d := (le_max_right b c).trans (le_max_right _ _)
  have h₁ (s : ℝ) (hs : s ∈ Ioo d (U 0)) := hu s ⟨hbd.trans_lt hs.1, hs.2⟩
  have h₂ (s : ℝ) (hs : s ∈ Ioo d (U 0)) := hv s ⟨hcd.trans_lt hs.1, hs.2⟩
  by_contra hfail
  have hdom (s : ℝ) (hs : s ∈ Ioo d (U 0)) : Y (r s) ≤ Z (t s) := by
    have h₁s := h₁ s hs
    have h₂s := h₂ s hs
    exact le_of_not_gt fun hl => hfail ⟨_, h₁s.pos, _, h₂s.pos, h₁s.branch, h₂s.branch,
      h₁s.height.trans h₂s.height.symm, hl, ((le_max_left _ _).trans_lt hs.1).trans_eq h₁s.height.symm⟩
  have hrt := inverse_order (hr.mono (Icc_subset_Icc_left hbd))
    (ht.mono (Icc_subset_Icc_left hcd)) hr0 ht0 h₁ h₂ hdom
  have hp := sub_pos.mpr hU.hp
  have hp0 := zero_lt_one.trans hU.hp
  have hm : StrictMonoOn (fun s => Z (t s) ^ p - Y (r s) ^ p) (Icc d (U 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hz.mono (Icc_subset_Icc_left hcd)).sub (hy.mono (Icc_subset_Icc_left hbd)))
    rw [interior_Icc]
    intro s hs
    have h₁s := h₁ s hs
    have h₂s := h₂ s hs
    have hshape : C K (r s) / S K (r s) < C k (t s) / S k (t s) :=
      lt_of_le_of_lt ((Hyperbolic.shape_decreasing hK).antitoneOn h₂s.pos h₁s.pos
        (hrt s (Ioo_subset_Icc_self hs))) (shape_increases hK hk h₂s.pos)
    have hdim : 0 < (m:ℝ) := Nat.cast_pos.mpr hU.hm
    have hl := mul_lt_mul_of_pos_left hshape hdim
    have hzpos := div_pos (c_pos k (t s)) (s_pos (hK.trans hk) h₂s.pos)
    rw [(h₂s.phase.sub h₁s.phase).deriv, sub_pos]
    apply mul_lt_mul_of_pos_left _ (div_pos hp0 hp)
    have hprod := (mul_lt_mul_of_pos_right hl (Real.rpow_pos_of_pos h₁s.speed (p-1))).trans_le
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₁s.speed.le (hdom s hs) hp.le)
        (mul_pos hdim hzpos).le)
    linarith only [hprod]
  obtain ⟨s,hs⟩ := exists_between hd
  have hlt := hm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hd.le) hs.2
  simp only [ht0, hr0, hV.pole, hU.pole, Real.zero_rpow hp0.ne', sub_zero,
    sub_neg] at hlt
  exact (not_lt_of_ge (Real.rpow_le_rpow (h₁ s hs).speed.le (hdom s hs) hp0.le)) hlt

theorem equal_pole (hU : InitialBranch m p (S K) f U Y)
    (hV : InitialBranch m p (S k) f V Z) (hK : 0 < K) (hk : K < k)
    (h0 : U 0 = V 0) :
    ∃ r > 0, ∃ t > 0, (∀ x ∈ Icc 0 r, 0 < U x) ∧ (∀ x ∈ Icc 0 t, 0 < V x) ∧
      U r = V t ∧ Z t < Y r := by
  obtain ⟨r,hr,t,ht,hu,hv,he,hl,_⟩ := equal_pole_near hU hV hK hk h0 hU.initial
  exact ⟨r,hr,t,ht,hu,hv,he,hl⟩

end PLaplace.Phase
