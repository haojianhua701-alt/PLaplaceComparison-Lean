module

public import RangedRadius

@[expose] public section

/-!
# Critical initial heights uniformly over a bounded curvature range

In dimension p = m + 1 we use the Pohozaev inequality only where the
initial branch is positive. A uniform bound on the product S Y away
from zero controls the source. Near zero the logarithmic growth estimate
improves that bound enough to control the full drop of the profile.
-/

noncomputable section
namespace PLaplace.Phase.Ranged
open Set Filter Topology PLaplace.Flux PLaplace.Existence

variable {m : ℕ} {p K k r R α B c : ℝ} {f U Y : ℝ → ℝ}

section Positive
variable (h : InitialBranch m p (weight k) f U Y) (hk : 0 ≤ k)
include h hk

private theorem local_kinetic_deriv {r : ℝ} (hr : 0 < r)
    (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    HasDerivAt (fun t => Y t ^ p)
      ((f (U r) - (m : ℝ) * (C k r / weight k r) * Y r ^ (p - 1)) *
      (p / (p - 1)) * Y r) r := by
  have hp : 0 < p - 1 := sub_pos.mpr h.hp
  have hy := speed_pos h hk hr (fun _ ht => hu _ (Ico_subset_Icc_self ht))
  have hQ := (speed_power_deriv h hk hr hu).rpow_const (p := p/(p-1))
    (Or.inl (Real.rpow_pos_of_pos hy (p-1)).ne')
  have he : p / (p - 1) - 1 = (p - 1)⁻¹ := by field_simp; ring
  rw [he, Real.rpow_rpow_inv hy.le hp.ne'] at hQ
  refine hQ.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with t ht
  rw [← Real.rpow_mul (h.nonneg _ ht.le), mul_div_cancel₀ p hp.ne']

section Pohozaev
variable (hp : p = (m:ℝ)+1) {J : ℝ → ℝ} (hj : ∀ x > 0, HasDerivAt J (f x) x)
include hp hj

private theorem local_pohozaev_deriv {r : ℝ} (hr : 0 < r)
    (hu : ∀ t ∈ Icc 0 r, 0 < U t) :
    HasDerivAt (fun t => weight k t ^ p * (((m:ℝ)/p) * Y t ^ p + J (U t)))
      (p * weight k r ^ m * C k r * J (U r)) r := by
  have hs := w_pos hk hr
  have hy := speed_pos h hk hr (fun _ ht => hu _ (Ico_subset_Icc_self ht))
  have hp0 := zero_lt_one.trans h.hp
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.hm
  have he : p-1 = (m:ℝ) := by linarith
  have hs' : weight k r ^ p = weight k r ^ m * weight k r := by
    rw [hp,Real.rpow_add_one hs.ne',Real.rpow_natCast]
  have hy' : Y r ^ p = Y r ^ m * Y r := by
    rw [hp,Real.rpow_add_one hy.ne',Real.rpow_natCast]
  have hspeed := (local_kinetic_deriv h hk hr hu).const_mul ((m:ℝ)/p)
  have hJ := (hj _ (hu r (right_mem_Icc.mpr hr.le))).comp r (h.du _ hr hu)
  have hd := ((w_deriv hk r).rpow_const (p := p) (Or.inl hs.ne')).fun_mul (hspeed.fun_add hJ)
  refine hd.congr_deriv (Eq.symm ?_)
  simp only [Function.comp_apply, he, Real.rpow_natCast, hs', hy']
  field_simp
  ring

theorem local_pohozaev {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hu : ∀ t ∈ Icc 0 r, 0 < U t)
    (hl : ∀ x ≥ U r, c * f x ≤ J x) :
    p*c * (Y r ^ m) ≤ ((m:ℝ)/p) * (weight k r * Y r) * Y r ^ m + weight k r * J (U r) := by
  have hp0 := zero_lt_one.trans h.hp
  let D (t : ℝ) := weight k t ^ p * (((m:ℝ)/p) * Y t ^ p + J (U t)) -
    p*c*(weight k t ^ m * Y t ^ (p-1))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 r) :
      HasDerivAt D (p * weight k t ^ m * C k t * J (U t) - p*c*(weight k t ^ m * f (U t))) t :=
    (local_pohozaev_deriv h hk hp hj ht.1 (fun _ hx =>
      hu _ ⟨hx.1,hx.2.trans ht.2.le⟩)).sub
      ((h.flux _ ht.1 (fun _ hx => hu _ ⟨hx.1,hx.2.trans ht.2.le⟩)).const_mul (p*c))
  have hmono : MonotoneOn D (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · have hS : Continuous (weight k) := continuous_iff_continuousAt.mpr
        fun t => (w_deriv hk t).continuousAt
      have hjc : ContinuousOn (fun t => J (U t)) (Icc 0 r) := by
        intro t ht
        exact (hj _ (hu t ht)).continuousAt.comp_continuousWithinAt
          (h.cu.mono Icc_subset_Ici_self t ht)
      have hy : ContinuousOn Y (Icc 0 r) := h.cy.mono Icc_subset_Ici_self
      have hf := (hS.pow m).continuousOn.mul
        (hy.rpow_const (p := p-1) (fun _ _ => Or.inr (sub_pos.mpr h.hp).le))
      exact ((hS.rpow_const (fun _ => Or.inr hp0.le)).continuousOn.mul
        ((continuousOn_const.mul (hy.rpow_const (fun _ _ => Or.inr hp0.le))).add hjc)).sub
          (continuousOn_const.mul hf)
    · rw [interior_Icc]
      exact fun t ht => (hd _ ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(hd _ ht).deriv]
    have hle := (decreasing h hk (r := r) (fun _ hx => hu _ (Ico_subset_Icc_self hx))).antitoneOn
      (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hr.le) ht.2.le
    have hl' := hl _ hle
    have hjp := (mul_pos hc (h.fpos _ (hu t (Ioo_subset_Icc_self ht)))).trans_le hl'
    have hC : 1 ≤ C k t := Real.one_le_cosh _
    have h1 : c * f (U t) ≤ C k t * J (U t) :=
      hl'.trans (le_mul_of_one_le_left hjp.le hC)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hp0 (pow_pos (w_pos hk ht.1) m)).le
    linarith only [h2]
  have hzero : D 0 = 0 := by
    simp [D,Real.zero_rpow hp0.ne',zero_pow h.hm.ne']
  have hle := hmono (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  rw [hzero] at hle
  have hs := w_pos hk hr
  have hy := speed_pos h hk hr (fun _ ht => hu _ (Ico_subset_Icc_self ht))
  have hs' : weight k r ^ p = weight k r ^ m * weight k r := by
    rw [hp,Real.rpow_add_one hs.ne',Real.rpow_natCast]
  have hy' : Y r ^ p = Y r ^ m * Y r := by
    rw [hp,Real.rpow_add_one hy.ne',Real.rpow_natCast]
  unfold D at hle
  rw [hs',hy',show p-1 = (m:ℝ) by linarith,Real.rpow_natCast] at hle
  apply le_of_mul_le_mul_left _ (pow_pos hs m)
  linarith only [hle]

end Pohozaev

theorem local_critical_drop (hp : p = (m:ℝ)+1) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hu : ∀ t ∈ Ico 0 r, 0 < U t)
    (hbar : ∀ t ∈ Ioo 0 r, δ * Y t ^ m ≤ weight k t * f (U t)) :
    U 0 - U r ≤ (m:ℝ)/δ * (weight k r * Y r) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.hm
  apply drop_of_derivative h hk hr hu
  intro t ht
  have hy := speed_pos h hk ht.1 (fun _ hx => hu _ ⟨hx.1,hx.2.trans ht.2⟩)
  have hyp := pow_pos hy m
  rw [show p-2 = (m:ℝ)-1 by linarith only [hp], show p-1 = (m:ℝ) by linarith only [hp],
    Real.rpow_sub_one hy.ne', Real.rpow_natCast, div_self hm.ne', sub_self, zero_mul,
    zero_mul, add_zero]
  calc
    Y t = (m:ℝ)/δ * (δ * Y t ^ m / ((m:ℝ) * (Y t ^ m / Y t))) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hbar t ht)
        (mul_pos hm (div_pos hyp hy)).le) (div_pos hm hδ).le


end Positive

/-- For p = m+1 the flux is the m-th power of S Y. -/
private theorem local_product_mono (h : InitialBranch m p (weight k) f U Y) (hk : 0 ≤ k)
    (hp : p = (m:ℝ)+1) (hu : ∀ t ∈ Icc 0 R, 0 < U t) :
    MonotoneOn (fun t => weight k t * Y t) (Ioc 0 R) := by
  intro x hx y hy hxy
  have hi := flux_mono h hk (r := R) (fun _ ht => hu _ (Ico_subset_Icc_self ht))
    (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy) hxy
  have h₁ := mul_nonneg (w_pos hk hx.1).le (h.nonneg x hx.1.le)
  have h₂ := mul_nonneg (w_pos hk hy.1).le (h.nonneg y hy.1.le)
  apply (Real.rpow_le_rpow_iff h₁ h₂ (sub_pos.mpr h.hp)).mp
  have he : p-1 = (m:ℝ) := by linarith
  simpa only [he,Real.rpow_natCast,mul_pow] using hi

private theorem local_force_bound (h : InitialBranch m p (weight k) f U Y) (hk : 0 ≤ k)
    (hkt : k ≤ K)
    (hp : p = (m:ℝ)+1) (hu : ∀ t ∈ Icc 0 R, 0 < U t) (h1 : R ≤ 1)
    {D : ℝ} (hD : weight k R * Y R ≤ D) {t : ℝ} (ht : t ∈ Ioc 0 R) :
    t^p * f (U t) ≤ ((m:ℝ)+1)*Real.cosh K*D^m := by
  have hs := w_pos hk ht.1
  have hy := h.nonneg t ht.1.le
  have hf := force_upper h hk ht.1 (fun _ hx => hu _ ⟨hx.1,hx.2.trans ht.2⟩)
  have hi := local_product_mono h hk hp hu ht ⟨ht.1.trans_le ht.2,le_rfl⟩ ht.2
  have hle := pow_le_pow_left₀ (mul_nonneg hs.le hy) (hi.trans hD) m
  have he : p-1 = (m:ℝ) := by linarith
  rw [he,Real.rpow_natCast] at hf
  have hC : C k t ≤ Real.cosh K := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hk ht.1.le),abs_of_nonneg (hk.trans hkt)]
    exact (mul_le_of_le_one_right hk (ht.2.trans h1)).trans hkt
  calc
    _ ≤ weight k t ^ p * f (U t) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht.1.le (w_ge hk ht.1.le) (zero_lt_one.trans h.hp).le)
      (h.fpos _ (hu _ (Ioc_subset_Icc_self ht))).le
    _ = weight k t ^ m * (weight k t * f (U t)) := by
      rw [hp,Real.rpow_add_one hs.ne',Real.rpow_natCast,mul_assoc]
    _ ≤ weight k t ^ m * (((m:ℝ)+1)*C k t*Y t^m) := mul_le_mul_of_nonneg_left hf (pow_pos hs m).le
    _ = ((m:ℝ)+1)*C k t*(weight k t*Y t)^m := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hC (by positivity))
      hle (pow_nonneg (mul_nonneg hs.le hy) m) (mul_nonneg (by positivity) (Real.cosh_pos _).le)

private theorem local_log_drop (h : InitialBranch m p (weight k) f U Y) (hk : 0 ≤ k)
    (hp : p = (m:ℝ)+1) {R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hu : ∀ t ∈ Icc 0 R, 0 < U t)
    (hw : ∀ t ∈ Ioc 0 R, weight k t * (c/t) ≤ B)
    (hbig : B < weight k r * Y r) : c * (Real.log R - Real.log r) ≤ U r := by
  have hd (t : ℝ) (ht : t ∈ Icc r R) :
      HasDerivAt (fun x => U x + c*Real.log x) (-Y t + c*t⁻¹) t := by
    have ht' := hr.trans_le ht.1
    exact (h.du _ ht' (fun _ hx => hu _ ⟨hx.1,hx.2.trans ht.2⟩)).add ((Real.hasDerivAt_log ht'.ne').const_mul c)
  have hanti : AntitoneOn (fun x => U x + c*Real.log x) (Icc r R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have ht := interior_subset hx
    have hxp := hr.trans_le ht.1
    have hle : c/x ≤ Y x := by
      apply le_of_mul_le_mul_left _ (w_pos hk hxp)
      exact (hw x ⟨hxp,ht.2⟩).trans (hbig.le.trans
        (local_product_mono h hk hp hu ⟨hr,hrR⟩ ⟨hxp,ht.2⟩ ht.1))
    rw [(hd x ht).deriv, ← div_eq_mul_inv]
    linarith only [hle]
  have hle : U R + c*Real.log R ≤ U r + c*Real.log r :=
    hanti (left_mem_Icc.mpr hrR) (right_mem_Icc.mpr hrR) hrR
  linarith only [hle,hu R (right_mem_Icc.mpr (hr.le.trans hrR))]

/-- A uniform slope bound strictly below the threshold needed by
the Pohozaev estimate. The constants depend on the fixed radius ρ. -/
private theorem local_small_slope (hm : 0 < m) (hp : p = (m:ℝ)+1)
    (hk : 0 < K) (ha : 0 < α) (hB : p/α < B)
    (hg : Tendsto (fun s => deriv f s / f s) atTop (𝓝 α))
    (hc : ContDiffOn ℝ 2 f (Ioi 0)) (hf : ∀ s > 0, 0 < f s)
    {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ 1) (D : ℝ) :
    ∃ r > 0, r ≤ ρ ∧ ∀ {k : ℝ} {U Y}, InitialBranch m p (weight k) f U Y → k ∈ Icc 0 K →
      (∀ t ∈ Icc 0 ρ, 0 < U t) → weight k ρ * Y ρ ≤ D →
        ∀ t ∈ Ioc 0 r, weight k t * Y t ≤ B := by
  have hp' : 0 < p := by rw [hp]; exact add_pos (Nat.cast_pos.mpr hm) zero_lt_one
  let C := ((m:ℝ)+1)*Real.cosh K*D^m
  obtain ⟨a,A,M,ha',hab,hg'⟩ := Hyperbolic.log_source_lower hp' ha hB hg hc hf
  obtain ⟨c,hca,hcb⟩ := exists_between
    ((div_lt_iff₀ ha').mpr (by rw [mul_comm]; exact hab) : p/a < B)
  have hc' := (div_pos hp' ha').trans hca
  have hac : p < a*c := by rw [mul_comm]; exact (div_lt_iff₀ ha').mp hca
  obtain ⟨R₀,hR₀,hw⟩ := Hyperbolic.small_radius_weight hk hc' hcb
  let R := min ρ R₀
  have hR : 0 < R := lt_min hρ hR₀
  have hRρ : R ≤ ρ := min_le_left _ _
  have hRR : R ≤ R₀ := min_le_right _ _
  let Q := max (a*M) (Real.log C + A)
  let L := (a*c*Real.log R - Q)/(a*c-p)
  obtain ⟨ε,hε,hlog⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot L))
  have he' : 0 < ε := hε
  refine ⟨min R (ε/2),lt_min hR (half_pos he'),(min_le_left _ _).trans hRρ,?_⟩
  intro k U Y h hkt hu hD t ht
  have ht' := ht.1
  obtain ⟨htR,hte⟩ := le_min_iff.mp ht.2
  have htρ := htR.trans hRρ
  have ht1 := htρ.trans h1
  have hsmall : Real.log t < L := hlog ⟨ht',hte.trans_lt (half_lt_self he')⟩
  have htop : a * U t + p * Real.log t ≤ Q := by
    rcases le_total (U t) M with hle | hge
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp'.le
        (Real.log_nonpos ht'.le ht1))).trans
          ((mul_le_mul_of_nonneg_left hle ha'.le).trans (le_max_left _ _))
    have hpU := hu _ ⟨ht'.le,htρ⟩
    have hlog' := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos ht' p) (hf _ hpU))
      (local_force_bound h hkt.1 hkt.2 hp hu h1 hD (t := t) ⟨ht',htρ⟩)
    rw [Real.log_mul (Real.rpow_pos_of_pos ht' p).ne' (hf _ hpU).ne',
      Real.log_rpow ht'] at hlog'
    apply le_trans _ (le_max_right _ _)
    linarith only [hlog',hg' _ hge]
  by_contra! hbig
  have hlower := local_log_drop h hkt.1 hp ht' htR
    (fun _ hx => hu _ ⟨hx.1,hx.2.trans hRρ⟩)
    (fun x hx => by
      have hxK := w_le hkt.1 hkt.2 hx.1.le
      rw [weight_hyperbolic hk] at hxK
      exact (mul_le_mul_of_nonneg_right hxK (div_pos hc' hx.1).le).trans
        (hw K hk le_rfl x ⟨hx.1,hx.2.trans hRR⟩)) hbig
  have hlt := (lt_div_iff₀ (sub_pos.mpr hac)).mp hsmall
  linarith only [htop,hlt,mul_le_mul_of_nonneg_left hlower ha'.le]


/-- Uniform bound for every initial branch that stays positive on [0,L].
No continuation beyond L is required in this argument. -/
theorem critical_local_height (hm : 0 < m) (hk : 0 < K) (hp : p = (m:ℝ)+1)
    (hH : Tendsto (Scale.H f p) atTop atTop) (ha : 0 < α)
    (hg : Tendsto (fun s => deriv f s / f s) atTop (𝓝 α))
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (L : ℝ) (hL : 0 < L) :
    ∃ B : ℝ, ∀ k ∈ Icc 0 K, ∀ U Y, InitialBranch m p (weight k) f U Y →
      (∀ t ∈ Icc 0 L, 0 < U t) → U 0 ≤ B := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp' : 1 < p := by linarith
  have hpp := zero_lt_one.trans hp'
  obtain ⟨z,hz,hz'⟩ := exists_between
    (div_lt_div_of_pos_right (show (m:ℝ) < p by linarith) ha)
  let c := z/p
  have hc : 0 < c := div_pos ((div_pos hm' ha).trans hz) hpp
  have hca : c*α < 1 := by
    rw [show c*α = z*α/p by unfold c; ring]
    exact (div_lt_one hpp).mpr ((lt_div_iff₀ ha).mp hz')
  have hpc : p*c = z := mul_div_cancel₀ _ hpp.ne'
  obtain ⟨J,M,D,hM,hD,hj,hj'⟩ := Hyperbolic.critical_primitive ha hc hca hf hpos hg
  have hmp := div_pos hm' hpp
  have hcmp : p/α < p*c / ((m:ℝ)/p) := by
    rw [lt_div_iff₀ hmp,hpc,show p/α*((m:ℝ)/p)=(m:ℝ)/α by field_simp]
    exact hz
  obtain ⟨B,hB,hB'⟩ := exists_between hcmp
  let δ := (p*c-(m:ℝ)/p*B)/D
  have hδ : 0 < δ := div_pos (sub_pos.mpr (by
    rw [mul_comm]; exact (lt_div_iff₀ hmp).mp hB')) hD
  let ρ := min (L/2) 1
  have hρ : 0 < ρ := lt_min (half_pos hL) zero_lt_one
  have h2ρ : 2*ρ ≤ L := by linarith only [show ρ ≤ L/2 from min_le_left _ _]
  obtain ⟨D₀,_,hD₀⟩ := bound_radius (m := m) hp' hk hH hρ
  obtain ⟨R,hR,hRρ,hi⟩ := local_small_slope hm hp hk ha hB hg hf hpos
    hρ (min_le_right _ _) D₀
  obtain ⟨A,_,hA⟩ := bound_radius (m := m) hp' hk hH hR
  let N := max M A + (m:ℝ)/δ*B
  refine ⟨max M N,?_⟩
  intro k hkt U Y h hU
  rcases le_or_gt (U 0) M with hlow | hhigh
  · exact hlow.trans (le_max_left _ _)
  have hlim (t : ℝ) (ht : t ≤ L) (x : ℝ) (hx : x ∈ Icc 0 t) : 0 < U x :=
    hU _ ⟨hx.1,hx.2.trans ht⟩
  have hρL : ρ ≤ L := by linarith only [hρ,h2ρ]
  have h2R : 2*R ≤ L := by linarith only [hRρ,h2ρ]
  have hRL := hRρ.trans hρL
  have hbnd := hi h hkt (hlim _ hρL) (hD₀ h hkt.1 hkt.2 (hlim _ h2ρ)).2
  have hd := decreasing h hkt.1 (r := R) (fun _ hx => hlim _ hRL _ (Ico_subset_Icc_self hx))
  have hdec : U R < U 0 := hd (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le) hR
  have htar := max_lt hhigh hdec
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hR.le (h.cu.mono Icc_subset_Ici_self)
    (show max M (U R) ∈ Icc (U R) (U 0) from ⟨le_max_right _ _,htar.le⟩)
  have hsp : 0 < s := lt_of_le_of_ne hs.1 (by
    intro e; rw [← e] at he; exact htar.ne he.symm)
  have hsL := hs.2.trans hRL
  have hbar (t : ℝ) (ht : t ∈ Ioo 0 s) :
      δ * Y t ^ m ≤ weight k t * f (U t) := by
    have htR := ht.2.le.trans hs.2
    have hu : M ≤ U t := (le_max_left M (U R)).trans
      (he.ge.trans (hd ⟨ht.1.le,htR⟩ hs ht.2).le)
    have hb := hbnd t ⟨ht.1,htR⟩
    have hz0 := local_pohozaev h hkt.1 hp hj hc ht.1 (hlim _ (htR.trans hRL))
      (fun x hx => (hj' x (hu.trans hx)).1)
    have hupper := mul_le_mul_of_nonneg_left (hj' _ hu).2 (w_pos hkt.1 ht.1).le
    have hy := pow_nonneg (h.nonneg t ht.1.le) m
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hmp.le) hy
    unfold δ
    rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    linarith only [hz0,hupper,hh]
  have hh := (local_critical_drop h hkt.1 hp hδ hsp
    (fun _ hx => hlim _ hsL _ (Ico_subset_Icc_self hx)) hbar).trans
      (mul_le_mul_of_nonneg_left (hbnd s ⟨hsp,hs.2⟩) (div_pos hm' hδ).le)
  have htop : U s ≤ max M A := he.le.trans (max_le_max le_rfl (hA h hkt.1 hkt.2 (hlim _ h2R)).1)
  apply le_trans _ (le_max_right M N)
  unfold N
  linarith only [hh,htop]

/-- Critical first-zero radii tend to zero as central heights diverge. -/
theorem critical_first_zero (hm : 0 < m) (hk : 0 < K) (hp : p = (m:ℝ)+1)
    (hH : Tendsto (Scale.H f p) atTop atTop) (ha : 0 < α)
    (hg : Tendsto (fun s => deriv f s / f s) atTop (𝓝 α))
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (r : ℝ) (hr : 0 < r) :
    ∃ B : ℝ, ∀ k ∈ Icc 0 K, ∀ U Y, InitialBranch m p (weight k) f U Y → B ≤ U 0 →
      ∃ R > 0, R ≤ r ∧ U R = 0 ∧ ∀ t ∈ Ico 0 R, 0 < U t := by
  obtain ⟨B,hB⟩ := critical_local_height hm hk hp hH ha hg hf hpos r hr
  refine ⟨B+1,?_⟩
  intro k hkt U Y h h0
  have hn : ¬ ∀ t ∈ Icc 0 r, 0 < U t := by
    intro hu
    have hle := hB k hkt U Y h hu
    linarith only [hle,h0]
  rcases h.alternative (weight_cont k).continuousOn (fun _ ht => w_pos hkt.1 ht) with
    he | ⟨R,hR,hz,hu,_⟩
  · exact (hn (fun _ ht => he.pos _ ht.1)).elim
  refine ⟨R,hR,?_,hz,hu⟩
  by_contra! hlt
  exact hn (fun _ ht => hu _ ⟨ht.1,ht.2.trans_lt hlt⟩)

end PLaplace.Phase.Ranged
