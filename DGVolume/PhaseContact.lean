module

public import PLaplaceApplications

/-!
# Strict interior comparison of two radial phase curves

Use the difference of the p-th powers of the speeds. Its first derivative
contains no source term. At a contact point the two logarithmic derivatives
of the area factors agree. The second derivative then has the strict sign
given by the difference of the squares of the curvatures.
-/

@[expose] public section

noncomputable section
namespace PLaplace.Phase
open Set Filter Topology PLaplace.Flux

variable {m : ℕ} {p K k r t s : ℝ} {f U V Y Z a b : ℝ → ℝ}

private theorem inverse_continuous {R : ℝ} (hu : StrictAntiOn U (Icc 0 R))
    (he : ∀ᶠ z in 𝓝 s, a z ∈ Ioo 0 R ∧ U (a z) = z) :
    ContinuousAt a s := by
  obtain ⟨hs,hs'⟩ := he.self_of_nhds
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases hx0 : 0 ≤ x
    · have hxr : x ∈ Icc 0 R := ⟨hx0, (hx.trans hs.2).le⟩
      have hlt : s < U x := by
        rw [← hs']
        exact hu hxr (Ioo_subset_Icc_self hs) hx
      filter_upwards [he, gt_mem_nhds hlt] with z hz hz'
      by_contra! hh
      have := hu.antitoneOn (Ioo_subset_Icc_self hz.1) hxr hh
      rw [hz.2] at this
      exact (not_le.mpr hz') this
    filter_upwards [he] with z hz
    exact (lt_of_not_ge hx0).trans hz.1.1
  · intro x hx
    by_cases hxR : x ≤ R
    · have hxr : x ∈ Icc 0 R := ⟨(hs.1.trans hx).le, hxR⟩
      have hlt : U x < s := by
        rw [← hs']
        exact hu (Ioo_subset_Icc_self hs) hxr hx
      filter_upwards [he, lt_mem_nhds hlt] with z hz hz'
      by_contra! hh
      have := hu.antitoneOn hxr (Ioo_subset_Icc_self hz.1) hh
      rw [hz.2] at this
      exact (not_le.mpr hz') this
    filter_upwards [he] with z hz
    exact hz.1.2.trans (lt_of_not_ge hxR)

private def drift (K r : ℝ) := C K r / S K r

private theorem drift_deriv (hK : 0 < K) (hr : 0 < r) :
    HasDerivAt (drift K) (K^2 - drift K r ^ 2) r := by
  have hs := s_pos hK hr
  refine ((c_deriv hK r).fun_div (s_deriv hK r) hs.ne').congr_deriv ?_
  unfold drift
  field_simp

private theorem power_deriv (h : InitialBranch m p (S K) f U Y)
    (hK : 0 < K) (hr : 0 < r) (hu : ∀ x ∈ Icc 0 r, 0 < U x) :
    HasDerivAt (fun x => Y x ^ (p-1))
      (f (U r) - (m : ℝ) * drift K r * Y r ^ (p-1)) r := by
  have hs := s_pos hK hr
  have ha := (h.flux r hr hu).div (Hyperbolic.area_deriv hK h.hm hr) (pow_pos hs m).ne'
  have hb := ha.congr_of_eventuallyEq (f₁ := fun x => Y x ^ (p-1)) (by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact (mul_div_cancel_left₀ _ (pow_pos (s_pos hK hx) m).ne').symm)
  refine hb.congr_deriv ?_
  unfold drift
  field_simp

private def term (p K : ℝ) (Y a : ℝ → ℝ) (s : ℝ) :=
  drift K (a s) * Y (a s) ^ (p-1)

private def termD (m : ℕ) (p K B y u : ℝ) :=
  ((K^2-B^2) * y ^ (p-1) + B * (u - (m:ℝ) * B * y ^ (p-1))) * (-y)⁻¹

private theorem phase_jet_at (h : InitialBranch m p (S K) f U Y)
    (hK : 0 < K) (hr : 0 < a s) (hu : ∀ x ∈ Icc 0 (a s), 0 < U x)
    (ca : ContinuousAt a s) (he : ∀ᶠ z in 𝓝 s, U (a z) = z) :
    0 < Y (a s) ∧
    HasDerivAt (fun z => Y (a z) ^ p) (p/(p-1) * (m * term p K Y a s - f s)) s ∧
    HasDerivAt (term p K Y a)
      (termD m p K (drift K (a s)) (Y (a s)) (f s)) s := by
  have hy := h.positive_speed
    (fun x _ => (s_deriv hK x).continuousAt.continuousWithinAt)
    (fun _ hx => s_pos hK hx) hr (fun _ hx => hu _ (Ico_subset_Icc_self hx))
  have hda := HasDerivAt.of_local_left_inverse ca (h.du _ hr hu) (neg_ne_zero.mpr hy.ne') he
  have hdz := power_deriv h hK hr hu
  rw [he.self_of_nhds] at hdz
  refine ⟨hy,?_,?_⟩
  · have hp := sub_pos.mpr h.hp
    have hd := (hdz.rpow_const (p := p/(p-1))
      (Or.inl (Real.rpow_pos_of_pos hy (p-1)).ne')).comp s hda
    have hpow : (Y (a s) ^ (p-1)) ^ (p/(p-1)-1) = Y (a s) := by
      rw [← Real.rpow_mul hy.le, show (p-1)*(p/(p-1)-1) = 1 by field_simp; ring,
        Real.rpow_one]
    rw [hpow] at hd
    have heq : (fun z => Y (a z) ^ p) =ᶠ[𝓝 s]
        (fun z => (Y (a z) ^ (p-1)) ^ (p/(p-1))) := by
      filter_upwards [ca.eventually (lt_mem_nhds hr)] with z hz
      rw [← Real.rpow_mul (h.nonneg _ hz.le), mul_div_cancel₀ _ hp.ne']
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    unfold term
    field_simp
    ring
  · exact ((drift_deriv hK hr).mul hdz).comp s hda

private theorem branch_jet (h : InitialBranch m p (S K) f U Y)
    (hK : 0 < K) (hr : 0 < r) (hu : ∀ x ∈ Icc 0 r, 0 < U x)
    (ha : a s = r) (ca : ContinuousAt a s) (he : ∀ᶠ z in 𝓝 s, U (a z) = z) :
    0 < Y r ∧
    (∀ᶠ z in 𝓝 s, 0 < Y (a z) ∧ HasDerivAt (fun u => Y (a u) ^ p)
      (p/(p-1) * (m * term p K Y a z - f z)) z) ∧
    HasDerivAt (term p K Y a) (termD m p K (drift K r) (Y r) (f s)) s := by
  subst r
  have hj := phase_jet_at h hK hr hu ca he
  refine ⟨hj.1, ?_, hj.2.2⟩
  have hn := Existence.positive_near h.cu hr hu
  obtain ⟨R,hR,hp⟩ := ((show ∀ᶠ R in 𝓝[>] (a s), a s < R from self_mem_nhdsWithin).and
    (hn.filter_mono nhdsWithin_le_nhds)).exists
  have hm := Existence.strict_decrease h
    (fun x _ => (s_deriv hK x).continuousAt.continuousWithinAt)
    (fun _ hx => s_pos hK hx) (R := R) (fun x hx => hp.2 x (Ico_subset_Icc_self hx))
  have hloc : ∀ᶠ z in 𝓝 s, a z ∈ Ioo 0 R ∧ U (a z) = z :=
    (ca.eventually (Ioo_mem_nhds hr hR)).and he
  filter_upwards [hloc.eventually_nhds,he.eventually_nhds,ca.eventually hn] with z hz hz' hzz
  have hj' := phase_jet_at h hK hzz.1 hzz.2 (inverse_continuous hm hz) hz'
  exact ⟨hj'.1,hj'.2.1⟩

private theorem second_at_max {W D : ℝ → ℝ} {d : ℝ}
    (hm : IsLocalMax W s) (h : ∀ᶠ z in 𝓝 s, HasDerivAt W (D z) z)
    (hd : HasDerivAt D d s) : d ≤ 0 := by
  let τ : ℝ → ℝ := fun t => t + s
  have ht (t : ℝ) : HasDerivAt τ 1 t := (hasDerivAt_id' t).add_const s
  have hz : τ 0 = s := zero_add s
  have hm' : IsLocalMax W (τ 0) := hz.symm ▸ hm
  have hmax : IsLocalMax (W ∘ τ) 0 := hm'.comp_continuous (ht 0).continuousAt
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (W ∘ τ) (D (τ t)) t := by
    have hc : Tendsto τ (𝓝 0) (𝓝 s) := hz ▸ (ht 0).continuousAt.tendsto
    filter_upwards [hc.eventually h] with t ht'
    simpa only [mul_one] using ht'.comp t (ht t)
  have hd' : HasDerivAt D d (τ 0) := hz.symm ▸ hd
  have hcomp : HasDerivAt (D ∘ τ) d 0 := by
    simpa only [mul_one] using hd'.comp 0 (ht 0)
  exact Normal.LocalData.second_nonpos hmax hnear.self_of_nhds
    (hcomp.congr_of_eventuallyEq (hnear.mono fun _ ht' => ht'.deriv))

/-- At equal positive heights on two positive branches the smaller-curvature
speed cannot touch the larger one from below. The common source cancels in
the differentiated phase difference, so differentiability of the source
is unnecessary. -/
theorem interior_contact (h : InitialBranch m p (S K) f U Y)
    (h' : InitialBranch m p (S k) f V Z) (hK : 0 < K) (hk : K < k)
    (hr : 0 < r) (ht : 0 < t) (hu : ∀ x ∈ Icc 0 r, 0 < U x)
    (hv : ∀ x ∈ Icc 0 t, 0 < V x) (ha : a s = r) (hb : b s = t)
    (ca : ContinuousAt a s) (cb : ContinuousAt b s)
    (he : ∀ᶠ z in 𝓝 s, U (a z) = z ∧ V (b z) = z ∧ Y (a z) ≤ Z (b z)) :
    Y r < Z t := by
  obtain ⟨hy,hdY,heY⟩ := branch_jet h hK hr hu ha ca (he.mono fun _ hz => hz.1)
  obtain ⟨_,hdZ,heZ⟩ := branch_jet h' (hK.trans hk) ht hv hb cb (he.mono fun _ hz => hz.2.1)
  have hle := he.self_of_nhds.2.2
  rw [ha,hb] at hle
  refine lt_of_le_of_ne hle ?_
  intro heq
  let W : ℝ → ℝ := fun z => Y (a z) ^ p - Z (b z) ^ p
  let c := p/(p-1) * (m:ℝ)
  have hp := zero_lt_one.trans h.hp
  have hp' := sub_pos.mpr h.hp
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.hm
  have hc : 0 < c := mul_pos (div_pos hp hp') hm
  let D : ℝ → ℝ := fun z => c * (term p K Y a z - term p k Z b z)
  have hd : ∀ᶠ z in 𝓝 s, HasDerivAt W (D z) z := by
    filter_upwards [hdY,hdZ] with z hz hz'
    refine (hz.2.fun_sub hz'.2).congr_deriv ?_
    unfold D c
    ring
  have hmax : IsLocalMax W s := by
    change ∀ᶠ z in 𝓝 s, W z ≤ W s
    filter_upwards [hdY,he] with z hz hz'
    simp only [W,ha,hb,heq,sub_self,sub_nonpos]
    exact Real.rpow_le_rpow hz.1.le hz'.2.2 hp.le
  have he0 := hd.self_of_nhds.deriv.symm.trans hmax.deriv_eq_zero
  have hM : drift K r = drift k t := by
    unfold D term at he0
    rw [ha,hb,← heq,← sub_mul] at he0
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he0).resolve_left hc.ne')).resolve_right
      (Real.rpow_pos_of_pos hy _).ne')
  have hDD := (heY.fun_sub heZ).const_mul c
  have hdd := second_at_max hmax hd hDD
  unfold termD at hdd
  rw [← heq,← hM] at hdd
  have hsq : 0 < k^2-K^2 := by nlinarith
  have hpos : 0 < c * ((k^2-K^2) * Y r ^ (p-1) / Y r) := by positivity
  apply (not_le.mpr hpos)
  convert hdd using 1
  rw [inv_neg]
  ring

end PLaplace.Phase
end
