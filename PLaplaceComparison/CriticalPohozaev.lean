module

public import PLaplaceComparison.Hyperbolic

@[expose] public section


/-!
# Pohozaev identity in the dimension p = m + 1

Differentiation uses the energy identity for the actual radial solution.
At the pole, continuity suffices to extend the monotonicity inequality.
-/

namespace PLaplace.Hyperbolic
open Set Flux

variable {m : ℕ} {p K : ℝ} {f U Y : ℝ → ℝ}
    (h : Radial m p (S K) f U Y) (hk : 0 < K) (hp : p = (m:ℝ)+1)
    {J : ℝ → ℝ} (hj : ∀ x > 0, HasDerivAt J (f x) x)
include h hk hp hj

theorem critical_pohozaev_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => S K t ^ p * (((m:ℝ)/p) * Y t ^ p + J (U t)))
      (p * S K r ^ m * C K r * J (U r)) r := by
  have hs := s_pos hk hr
  have hy := speed_pos h hk hr
  have hp0 := zero_lt_one.trans h.hp
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr h.hm
  have he : p-1 = (m:ℝ) := by linarith
  have hs' : S K r ^ p = S K r ^ m * S K r := by
    rw [hp,Real.rpow_add_one hs.ne',Real.rpow_natCast]
  have hy' : Y r ^ p = Y r ^ m * Y r := by
    rw [hp,Real.rpow_add_one hy.ne',Real.rpow_natCast]
  have hspeed := (energy_deriv h hk hr).const_mul ((m:ℝ)/p)
  have hJ := (hj _ (h.pos r hr.le)).comp r (h.du _ hr)
  have hd := ((s_deriv hk r).rpow_const (p := p) (Or.inl hs.ne')).fun_mul (hspeed.fun_add hJ)
  refine hd.congr_deriv (Eq.symm ?_)
  simp only [Function.comp_apply, he, Real.rpow_natCast, hs', hy']
  field_simp
  ring

theorem critical_pohozaev {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hl : ∀ x ≥ U r, c * f x ≤ J x) :
    p*c * (Y r ^ m) ≤ ((m:ℝ)/p) * (S K r * Y r) * Y r ^ m + S K r * J (U r) := by
  have hp0 := zero_lt_one.trans h.hp
  let D (t : ℝ) := S K t ^ p * (((m:ℝ)/p) * Y t ^ p + J (U t)) -
    p*c*(S K t ^ m * Y t ^ (p-1))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 r) :
      HasDerivAt D (p * S K t ^ m * C K t * J (U t) - p*c*(S K t ^ m * f (U t))) t :=
    (critical_pohozaev_deriv h hk hp hj ht.1).sub ((h.flux _ ht.1).const_mul (p*c))
  have hmono : MonotoneOn D (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · have hS : Continuous (S K) := continuous_iff_continuousAt.mpr
        fun t => (s_deriv hk t).continuousAt
      have hjc : ContinuousOn (fun t => J (U t)) (Ici 0) := by
        intro t ht
        exact (hj _ (h.pos t ht)).continuousAt.comp_continuousWithinAt (h.cu t ht)
      exact (((hS.rpow_const (fun _ => Or.inr hp0.le)).continuousOn.mul
        ((continuousOn_const.mul (h.cy.rpow_const (fun _ _ => Or.inr hp0.le))).add hjc)).sub
          (continuousOn_const.mul (flux_continuous h hk))).mono Icc_subset_Ici_self
    · rw [interior_Icc]
      exact fun t ht => (hd _ ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(hd _ ht).deriv]
    have hle := (decreasing h hk).antitoneOn ht.1.le hr.le ht.2.le
    have hl' := hl _ hle
    have hjp := (mul_pos hc (h.fpos _ (h.pos t ht.1.le))).trans_le hl'
    have hC : 1 ≤ C K t := Real.one_le_cosh _
    have h1 : c * f (U t) ≤ C K t * J (U t) :=
      hl'.trans (le_mul_of_one_le_left hjp.le hC)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hp0 (pow_pos (s_pos hk ht.1) m)).le
    linarith only [h2]
  have hzero : D 0 = 0 := by
    simp [D,S,Real.zero_rpow hp0.ne',zero_pow h.hm.ne']
  have hle := hmono (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  rw [hzero] at hle
  have hs := s_pos hk hr
  have hy := speed_pos h hk hr
  have hs' : S K r ^ p = S K r ^ m * S K r := by
    rw [hp,Real.rpow_add_one hs.ne',Real.rpow_natCast]
  have hy' : Y r ^ p = Y r ^ m * Y r := by
    rw [hp,Real.rpow_add_one hy.ne',Real.rpow_natCast]
  unfold D at hle
  rw [hs',hy',show p-1 = (m:ℝ) by linarith,Real.rpow_natCast] at hle
  apply le_of_mul_le_mul_left _ (pow_pos hs m)
  linarith only [hle]

end PLaplace.Hyperbolic
