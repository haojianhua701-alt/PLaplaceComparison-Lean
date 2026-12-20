module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public import PLaplaceComparison.Hyperbolic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section


/-!
# A small-radius slope bound at p = n

At p = n the product of the area radius and the speed is nondecreasing.
A value above B at t would force U(t) ≥ c log(R/t) with c < B chosen
above p/α. The bound on t^p f(U(t)) gives a conflicting upper estimate
for U(t). All constants are uniform over bounded curvature parameters.
-/

namespace PLaplace.Hyperbolic
open Set Filter Topology Flux
noncomputable section

variable {m : ℕ} {p K T α B c a r : ℝ} {f U Y : ℝ → ℝ}

theorem critical_product_mono (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hp : p = (m:ℝ)+1) :
    MonotoneOn (fun x => S K x * Y x) (Ioi 0) := by
  have hi : StrictMonoOn (fun t => S K t ^ m * Y t ^ (p-1)) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (flux_continuous h hk)
    rw [interior_Ici]
    intro t ht
    have ht' : 0 < t := ht
    rw [(h.flux t ht').deriv]
    exact mul_pos (pow_pos (s_pos hk ht') m) (h.fpos _ (h.pos t ht'.le))
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  apply (Real.rpow_le_rpow_iff (mul_pos (s_pos hk hx') (speed_pos h hk hx')).le
    (mul_pos (s_pos hk hy') (speed_pos h hk hy')).le (sub_pos.mpr h.hp)).mp
  rw [Real.mul_rpow (s_pos hk hx').le (speed_pos h hk hx').le,
      Real.mul_rpow (s_pos hk hy').le (speed_pos h hk hy').le]
  have hpow (t : ℝ) : S K t ^ (p-1) = S K t ^ m := by
    rw [hp,add_sub_cancel_right,Real.rpow_natCast]
  rw [hpow,hpow]
  exact hi.monotoneOn hx'.le hy'.le hxy

theorem log_source_lower (hp : 0 < p) (ha : 0 < α) (hB : p/α < B)
    (hg : Tendsto (fun s => deriv f s / f s) atTop (𝓝 α))
    (hc : ContDiffOn ℝ 2 f (Ioi 0)) (hf : ∀ s > 0, 0 < f s) :
    ∃ a A M : ℝ, 0 < a ∧ p < a*B ∧ ∀ s ≥ M, a*s ≤ Real.log (f s) + A := by
  have hb := (div_pos hp ha).trans hB
  obtain ⟨a,hpa,ha'⟩ := exists_between
    ((div_lt_iff₀ hb).mpr (by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hB) : p/B < α)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0:ℝ)).and (hg.eventually (lt_mem_nhds ha')))
  refine ⟨a,a*M-Real.log (f M),M,(div_pos hp hb).trans hpa,(div_lt_iff₀ hb).mp hpa,?_⟩
  have hd (t : ℝ) (ht : M ≤ t) :
      HasDerivAt (fun x => Real.log (f x) - a*x) (deriv f t / f t - a) t := by
    have hft := (hc.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds (hM t ht).1)
    simpa using (hft.hasDerivAt.log (hf t (hM t ht).1).ne').fun_sub
      ((hasDerivAt_id' t).const_mul a)
  have hmon : MonotoneOn (fun x => Real.log (f x) - a*x) (Ici M) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact sub_nonneg.mpr (le_of_lt (hM x (interior_subset hx)).2)
  intro s hs
  have hle : Real.log (f M) - a*M ≤ Real.log (f s) - a*s :=
    hmon le_rfl hs hs
  linarith only [hle]

theorem small_radius_weight (hT : 0 < T) (hc : 0 < c) (hcB : c < B) :
    ∃ R > 0, ∀ K, 0 < K → K ≤ T → ∀ t ∈ Ioc 0 R, S K t * (c/t) ≤ B := by
  have ht : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
    have hs := (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
    simpa only [zero_add,Real.sinh_zero,Real.cosh_zero,sub_zero,smul_eq_mul,div_eq_inv_mul] using hs
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht.eventually (gt_mem_nhds ((one_lt_div hc).mpr hcB)))
  have he' : 0 < ε := hε
  refine ⟨(ε/2)/T,by positivity,?_⟩
  intro K hk hkT t htr
  have ht' := htr.1
  have hxt : K*t < ε :=
    (mul_le_mul_of_nonneg_right hkT ht'.le).trans_lt
      (lt_of_le_of_lt ((mul_comm T t).trans_le ((le_div_iff₀ hT).mp htr.2))
        (half_lt_self he'))
  have hv : Real.sinh (K*t)/(K*t) < B/c := he ⟨mul_pos hk ht',hxt⟩
  calc
    _ = (Real.sinh (K*t)/(K*t))*c := by unfold S; field_simp
    _ ≤ _ := ((lt_div_iff₀ hc).mp hv).le

theorem critical_log_drop (h : Radial m p (S K) f U Y) (hk : 0 < K)
    (hp : p = (m:ℝ)+1) {R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hw : ∀ t ∈ Ioc 0 R, S K t * (c/t) ≤ B)
    (hbig : B < S K r * Y r) : c * (Real.log R - Real.log r) ≤ U r := by
  have hd (t : ℝ) (ht : t ∈ Icc r R) :
      HasDerivAt (fun x => U x + c*Real.log x) (-Y t + c*t⁻¹) t := by
    have ht' := hr.trans_le ht.1
    exact (h.du _ ht').add ((Real.hasDerivAt_log ht'.ne').const_mul c)
  have hanti : AntitoneOn (fun x => U x + c*Real.log x) (Icc r R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have ht := interior_subset hx
    have hxp := hr.trans_le ht.1
    have hle : c/x ≤ Y x := by
      apply le_of_mul_le_mul_left _ (s_pos hk hxp)
      exact (hw x ⟨hxp,ht.2⟩).trans (hbig.le.trans
        (critical_product_mono h hk hp hr hxp ht.1))
    rw [(hd x ht).deriv, ← div_eq_mul_inv]
    linarith only [hle]
  have hle : U R + c*Real.log R ≤ U r + c*Real.log r :=
    hanti (left_mem_Icc.mpr hrR) (right_mem_Icc.mpr hrR) hrR
  linarith only [hle,h.pos R (hr.le.trans hrR)]

/-- Uniform critical slope estimate for bounded positive curvature parameters.
The local bound on the source at the current height is stated explicitly. -/
theorem small_slope_bound {m : ℕ} {p T α B : ℝ} {f : ℝ → ℝ}
    (hm : 0 < m) (hp : p = (m:ℝ)+1) (hT : 0 < T) (ha : 0 < α) (hB : p/α < B)
    (hg : Tendsto (fun s => deriv f s / f s) atTop (𝓝 α))
    (hc : ContDiffOn ℝ 2 f (Ioi 0)) (hf : ∀ s > 0, 0 < f s)
    (hupper : ∃ C : ℝ, ∀ {K : ℝ} {U Y : ℝ → ℝ}, Radial m p (S K) f U Y →
      0 < K → K ≤ T → ∀ t ∈ Ioc 0 1, t^p * f (U t) ≤ C) :
    ∃ r > 0, ∀ {K : ℝ} {U Y : ℝ → ℝ}, Radial m p (S K) f U Y →
      0 < K → K ≤ T → ∀ t ∈ Ioc 0 r, S K t * Y t ≤ B := by
  have hp' : 0 < p := by rw [hp]; exact add_pos (Nat.cast_pos.mpr hm) zero_lt_one
  obtain ⟨C,hC⟩ := hupper
  obtain ⟨a,A,M,ha',hab,hg'⟩ := log_source_lower hp' ha hB hg hc hf
  obtain ⟨c,hca,hcb⟩ := exists_between
    ((div_lt_iff₀ ha').mpr (by rw [mul_comm]; exact hab) : p/a < B)
  have hc' := (div_pos hp' ha').trans hca
  have hac : p < a*c := by rw [mul_comm]; exact (div_lt_iff₀ ha').mp hca
  obtain ⟨R,hR,hw⟩ := small_radius_weight hT hc' hcb
  let Q := max (a*M) (Real.log C + A)
  let L := (a*c*Real.log R - Q)/(a*c-p)
  obtain ⟨ε,hε,hlog⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot L))
  have he' : 0 < ε := hε
  refine ⟨min R (min 1 (ε/2)),lt_min hR (lt_min zero_lt_one (half_pos he')),?_⟩
  intro K U Y h hk hkT t ht
  have ht' := ht.1
  obtain ⟨htR,htr⟩ := le_min_iff.mp ht.2
  obtain ⟨ht1,hte⟩ := le_min_iff.mp htr
  have hsmall : Real.log t < L := hlog ⟨ht',hte.trans_lt (half_lt_self he')⟩
  have hu : a * U t + p * Real.log t ≤ Q := by
    rcases le_total (U t) M with hle | hge
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp'.le
        (Real.log_nonpos ht'.le ht1))).trans
          ((mul_le_mul_of_nonneg_left hle ha'.le).trans (le_max_left _ _))
    have hpU := h.pos _ ht'.le
    have hlog' := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos ht' p) (hf _ hpU))
      (hC h hk hkT t ⟨ht',ht1⟩)
    rw [Real.log_mul (Real.rpow_pos_of_pos ht' p).ne' (hf _ hpU).ne',
      Real.log_rpow ht'] at hlog'
    apply le_trans _ (le_max_right _ _)
    linarith only [hlog',hg' _ hge]
  by_contra! hbig
  have hlower := critical_log_drop h hk hp ht' htR (hw K hk hkT) hbig
  have hlt := (lt_div_iff₀ (sub_pos.mpr hac)).mp hsmall
  linarith only [hu,hlt,mul_le_mul_of_nonneg_left hlower ha'.le]

end
end PLaplace.Hyperbolic
