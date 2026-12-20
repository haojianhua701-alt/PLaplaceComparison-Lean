module

public import PLaplaceComparison.TailBound
public import PLaplaceComparison.Scale

@[expose] public section


/-! Uniform bounds at positive radii for entire hyperbolic profiles. -/
namespace PLaplace.Hyperbolic
open Set Filter Topology Flux
variable {m : ℕ} {p K T r : ℝ} {f U Y : ℝ → ℝ}

theorem area_ge (hk : 0 < K) (hr : 0 ≤ r) : r ≤ S K r := by
  apply (le_div_iff₀ hk).mpr
  rw [mul_comm]
  exact Real.self_le_sinh_iff.mpr (mul_nonneg hk.le hr)

theorem cosh_bound (hk : 0 < K) (ht : K ≤ T) (hr : r ∈ Ioc 0 1) :
    C K r ≤ Real.cosh T := by
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_pos (mul_pos hk hr.1),abs_of_pos (hk.trans_le ht)]
  exact (mul_le_of_le_one_right hk.le hr.2).trans ht

theorem force_upper (h : Radial m p (S K) f U Y) (hk : 0 < K) (hr : 0 < r) :
    S K r * f (U r) ≤ ((m:ℝ)+1)*C K r*Y r ^ (p-1) := by
  have h1 := lemma_4_9 h hk hr
  have h2 := h1.1.trans_lt h1.2
  rw [(h.du r hr).deriv,abs_neg,abs_of_pos (speed_pos h hk hr)] at h2
  have he : ((m:ℝ)+1)*K / Real.tanh (K*r) = ((m:ℝ)+1)*C K r / S K r := by
    unfold S C
    rw [Real.tanh_eq_sinh_div_cosh]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [he] at h2
  rw [mul_comm (S K r)]
  exact ((div_lt_div_iff₀ (Real.rpow_pos_of_pos (speed_pos h hk hr) _) (s_pos hk hr)).mp h2).le

theorem bound_radius {m : ℕ} (hp : 1 < p) (_ht : 0 < T)
    (hH : Tendsto (Scale.H f p) atTop atTop) (hr : r ∈ Ioc 0 1) :
    ∃ D > 0, ∀ {K : ℝ} {U Y : ℝ → ℝ}, Radial m p (S K) f U Y →
      0 < K → K ≤ T → U r ≤ D ∧ S K r * Y r ≤ D := by
  let A := (m:ℝ) * Real.cosh T / (p-1)
  have hq := sub_pos.mpr hp
  have hc := Real.cosh_pos T
  have hA : 0 ≤ A := by unfold A; positivity
  let B := (((m:ℝ)+1)*Real.cosh T/r)*(A/r)^(p-1)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hH.eventually (eventually_gt_atTop B))
  let D := max M 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right M 1)
  refine ⟨max D (A*D),hD.trans_le (le_max_left _ _),?_⟩
  intro K U Y h hk hkt
  have hu := h.pos _ hr.1.le
  have hy := speed_pos h hk hr.1
  have hS := s_pos hk hr.1
  have hC := cosh_bound hk hkt hr
  have hz : S K r * (Y r / U r) ≤ A := by
    have he := (log_gradient_bound h hk hr.1).le
    rw [show (m:ℝ)*(C K r / S K r)/(p-1) = ((m:ℝ)*C K r/(p-1))/S K r by ring] at he
    rw [mul_comm]
    exact ((le_div_iff₀ hS).mp he).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC (by positivity)) hq.le)
  have hY : Y r / U r ≤ A/r :=
    (le_div_iff₀ hr.1).mpr (by rw [mul_comm]; exact
      (mul_le_mul_of_nonneg_right (area_ge hk hr.1.le) (div_pos hy hu).le).trans hz)
  have hforce : f (U r) / Y r^(p-1) ≤ ((m:ℝ)+1)*Real.cosh T/r := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hy _) hr.1).mpr
    rw [mul_comm (f (U r))]
    exact (mul_le_mul_of_nonneg_right (area_ge hk hr.1.le) (h.fpos _ hu).le).trans
      ((force_upper h hk hr.1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC (by positivity)) (Real.rpow_pos_of_pos hy _).le))
  have hh : Scale.H f p (U r) ≤ B := by
    calc
      _ = (f (U r) / Y r ^ (p-1)) * (Y r / U r)^(p-1) := by
        unfold Scale.H
        rw [Real.div_rpow hy.le hu.le]
        exact (div_mul_div_cancel₀ (Real.rpow_pos_of_pos hy _).ne').symm
      _ ≤ _ := mul_le_mul hforce (Real.rpow_le_rpow (div_pos hy hu).le hY hq.le)
        (Real.rpow_nonneg (div_pos hy hu).le _) (div_nonneg (by positivity) hr.1.le)
  have hlt : U r < M := lt_of_not_ge (fun he => (not_lt_of_ge hh) (hM _ he))
  have hub : U r ≤ D := hlt.le.trans (le_max_left _ _)
  refine ⟨hub.trans (le_max_left _ _),?_⟩
  rw [← mul_div_assoc] at hz
  exact (((div_le_iff₀ hu).mp hz).trans (mul_le_mul_of_nonneg_left hub hA)).trans (le_max_right _ _)

theorem upper_force_critical (hm : 0 < m) (hp : p = (m:ℝ)+1) (hT : 0 < T)
    (hH : Tendsto (Scale.H f p) atTop atTop) :
    ∃ B : ℝ, ∀ {K : ℝ} {U Y : ℝ → ℝ}, Radial m p (S K) f U Y →
      0 < K → K ≤ T → ∀ t ∈ Ioc 0 1, t^p * f (U t) ≤ B := by
  have hp' : 1 < p := by rw [hp]; exact lt_add_of_pos_left _ (Nat.cast_pos.mpr hm)
  obtain ⟨D,hD,hd⟩ := bound_radius (m := m) hp' hT hH (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)
  refine ⟨((m:ℝ)+1)*Real.cosh T * D^m,?_⟩
  intro K U Y h hk hkt t ht
  have hs := s_pos hk ht.1
  have hy := speed_pos h hk ht.1
  have h1 := s_pos hk zero_lt_one
  have hy1 := speed_pos h hk zero_lt_one
  have hf : MonotoneOn (fun x => S K x ^ m * Y x ^ (p-1)) (Ici 0) := by
    apply StrictMonoOn.monotoneOn
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (flux_continuous h hk)
    rw [interior_Ici]
    intro x hx
    rw [(h.flux x hx).deriv]
    exact mul_pos (pow_pos (s_pos hk hx) _) (h.fpos _ (h.pos _ (le_of_lt hx)))
  have hi := hf ht.1.le (show (0:ℝ) ≤ 1 from zero_le_one) ht.2
  have hf' := force_upper h hk ht.1
  have he : p-1 = (m:ℝ) := by rw [hp]; ring
  simp only [he, Real.rpow_natCast, ← mul_pow] at hi
  rw [he, Real.rpow_natCast] at hf'
  have hD' := hi.trans (pow_le_pow_left₀ (mul_pos h1 hy1).le (hd h hk hkt).2 m)
  have ht' := ht.1
  calc
    _ ≤ S K t ^ p * f (U t) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht'.le (area_ge hk ht'.le) (zero_lt_one.trans hp').le)
      (h.fpos _ (h.pos _ ht'.le)).le
    _ = S K t ^ m * (S K t * f (U t)) := by
      rw [hp,Real.rpow_add_one hs.ne',Real.rpow_natCast,mul_assoc]
    _ ≤ S K t ^ m * (((m:ℝ)+1)*C K t*Y t^m) :=
      mul_le_mul_of_nonneg_left hf' (by positivity)
    _ = ((m:ℝ)+1)*C K t*(S K t*Y t)^m := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (cosh_bound hk hkt ht) (by positivity))
      hD' (by positivity) (mul_nonneg (by positivity) (Real.cosh_pos _).le)

end PLaplace.Hyperbolic
