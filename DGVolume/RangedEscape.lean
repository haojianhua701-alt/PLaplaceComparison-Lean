module

public import PLaplaceApplications

@[expose] public section

/-!
# Uniformly large speeds near the first zero in the critical dimension

Write b for the initial height. On the way to b − 1 the source is
comparable with f(b). Two applications of the mean value theorem bound
the flux from below at that height. When p = m + 1 this is a positive
constant independent of b and k. A small crossing radius forces a large
speed at every subsequent height, including zero, uniformly for 0 ≤ k ≤ K.
-/

namespace PLaplace.Phase.Ranged
open Set Filter Topology Existence

variable {m : ℕ} {p K α R : ℝ} {f U Y : ℝ → ℝ}

private theorem unit_ratio (ha : 0 < α)
    (hg : Tendsto (fun s => deriv f s / f s) atTop (𝓝 α))
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s) :
    ∃ B : ℝ, ∀ b ≥ B, 0 < b - 1 ∧ Real.exp (-(α+α)) * f b ≤ f (b-1) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    (hg.eventually (gt_mem_nhds (lt_add_of_pos_right α ha))))
  refine ⟨A + 1, ?_⟩
  intro b hb
  have hA' : A ≤ b-1 := by linarith
  have hb' : 0 < b-1 := (hA _ hA').1
  have hb0 : 0 < b := by linarith
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun x => Real.log (f x)) (deriv f s / f s) s :=
    ((hf.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hs)).hasDerivAt.log (hpos s hs).ne'
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun x => Real.log (f x))
    (fun x => deriv f x / f x) (sub_lt_self b zero_lt_one)
    (fun x hx => (hd x (hb'.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (hb'.trans hx.1))
  rw [show b - (b-1) = 1 by ring, div_one] at he
  have hlt : deriv f s / f s < α+α := (hA s (hA'.trans hs.1.le)).2
  refine ⟨hb', ?_⟩
  calc
    _ = Real.exp (-(α+α) + Real.log (f b)) := by rw [Real.exp_add, Real.exp_log (hpos _ hb0)]
    _ ≤ Real.exp (Real.log (f (b-1))) := Real.exp_le_exp.mpr (by linarith only [hlt,he])
    _ = _ := Real.exp_log (hpos _ hb')

private theorem radius_lower (hk : 0 ≤ K) {t : ℝ} (ht : 0 ≤ t) : t ≤ weight K t := by
  rcases hk.eq_or_lt with h | h
  · simp [← h]
  rw [weight_hyperbolic h]
  exact Hyperbolic.area_ge h ht

variable (hk : 0 ≤ K) (hp : p = (m:ℝ)+1)
  (h : InitialBranch m p (weight K) f U Y) (hu : ∀ t ∈ Ico 0 R, 0 < U t)

include hp h hu in
private theorem critical_secant {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ R) :
    ∃ z ∈ Ioo x y, weight K y ^ m * Y y ^ m - weight K x ^ m * Y x ^ m =
      weight K z ^ m * f (U z) * (y - x) := by
  have hc : ContinuousOn (fun s => weight K s ^ m * Y s ^ (p-1)) (Icc x y) :=
    (((weight_cont K).continuousOn.pow m).mul
      (h.cy.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr h.hp.le)))).mono
        (fun _ ht => hx.trans ht.1)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun s => weight K s ^ m * Y s ^ (p-1))
    (fun s => weight K s ^ m * f (U s)) hxy hc (fun s hs =>
      h.flux s (hx.trans_lt hs.1) (fun t ht => hu t ⟨ht.1,ht.2.trans_lt (hs.2.trans_le hy)⟩))
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
  have he' : p-1 = (m:ℝ) := by rw [hp]; ring
  simp only [he', Real.rpow_natCast] at he
  exact ⟨z,hz,he.symm⟩

include hk hp h hu in
private theorem drop_time {t : ℝ} (ht : 0 < t) (htR : t ≤ R) (he : U t = U 0 - 1) :
    1 ≤ t ^ (m+1) * f (U 0) := by
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope U (fun s => -Y s) ht
    (h.cu.mono Icc_subset_Ici_self)
    (fun s hs => h.du s hs.1 (fun r hr => hu r ⟨hr.1,hr.2.trans_lt (hs.2.trans_le htR)⟩))
  rw [sub_zero, eq_div_iff ht.ne', he] at hx'
  have hxt : Y x * t = 1 := by linarith only [hx']
  obtain ⟨z,hz,hz'⟩ := critical_secant hp h hu le_rfl hx.1 (hx.2.le.trans htR)
  simp only [h.pole, zero_pow h.hm.ne', mul_zero, sub_zero] at hz'
  have hd := Existence.strict_decrease h (weight_cont K).continuousOn (fun _ hs => weight_pos K hk _ hs) hu
  have hzR : z < R := hz.2.trans (hx.2.trans_le htR)
  have hzu := hu z ⟨hz.1.le,hzR⟩
  have hle := hd ⟨le_rfl,hz.1.le.trans hzR.le⟩ ⟨hz.1.le,hzR.le⟩ hz.1
  have hforce := h.fmono hzu h.initial hle.le
  have hs := pow_pos (weight_pos K hk _ hx.1) m
  have hspeed : Y x ^ m ≤ t * f (U 0) := by
    apply le_of_mul_le_mul_left _ hs
    calc
      _ = weight K z ^ m * f (U z) * x := hz'
      _ ≤ weight K x ^ m * f (U 0) * t :=
        mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (weight_pos K hk _ hz.1).le ((weight_strictMono K hk).monotone hz.2.le) m)
          hforce (h.fpos _ hzu).le hs.le) hx.2.le hx.1.le (mul_pos hs (h.fpos _ h.initial)).le
      _ = _ := by ring
  calc
    1 = Y x ^ m * t ^ m := by rw [← mul_pow, hxt, one_pow]
    _ ≤ (t * f (U 0)) * t ^ m := mul_le_mul_of_nonneg_right hspeed (pow_pos ht m).le
    _ = _ := by rw [pow_succ]; ring

include hk hp h hu in
private theorem drop_flux {t c : ℝ} (ht : 0 < t) (htR : t ≤ R) (he : U t = U 0 - 1)
    (hc : 0 < c) (hpos : 0 < U t) (hforce : c * f (U 0) ≤ f (U t)) :
    c / 2^(m+1) ≤ weight K t ^ m * Y t ^ m := by
  have hhalf := half_pos ht
  obtain ⟨z,hz,hz'⟩ := critical_secant hp h hu hhalf.le (half_lt_self ht) htR
  rw [show t - t/2 = t/2 by ring] at hz'
  have hz0 := hhalf.trans hz.1
  have hd := Existence.strict_decrease h (weight_cont K).continuousOn (fun _ hs => weight_pos K hk _ hs) hu
  have hle := hd ⟨hz0.le,hz.2.le.trans htR⟩ ⟨ht.le,htR⟩ hz.2
  have hforce' := hforce.trans (h.fmono hpos (hpos.trans hle) hle.le)
  have hS := weight_pos K hk _ hz0
  calc
    _ ≤ c / 2^(m+1) * (t ^ (m+1) * f (U 0)) :=
      le_mul_of_one_le_right (by positivity) (drop_time hk hp h hu ht htR he)
    _ = (t/2)^m * (c * f (U 0)) * (t/2) := by rw [div_pow, pow_succ, pow_succ]; ring
    _ ≤ weight K z ^ m * f (U z) * (t/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (pow_le_pow_left₀ hhalf.le (hz.1.le.trans (radius_lower hk hz0.le)) m)
        hforce' (mul_pos hc (h.fpos _ h.initial)).le (pow_pos hS m).le) hhalf.le
    _ ≤ _ := by
      rw [← hz']
      exact sub_le_self _ (mul_nonneg (pow_pos (weight_pos K hk _ hhalf) m).le
        (pow_nonneg (h.nonneg _ hhalf.le) _))

/-- Uniform escape of the speed on all bounded height ranges, for a branch
of sufficiently large central height whose first zero lies sufficiently
close to the pole. The estimate includes the crossing point itself. -/
theorem critical_escape (hm : 0 < m) (hk : 0 < K) (hp : p = (m:ℝ)+1)
    (ha : 0 < α) (hg : Tendsto (fun s => deriv f s / f s) atTop (𝓝 α))
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s) (a M : ℝ) :
    ∃ r > 0, ∃ B : ℝ, ∀ k ∈ Icc 0 K, ∀ U Y, InitialBranch m p (weight k) f U Y → B ≤ U 0 →
      ∀ R > 0, R ≤ r → U R = 0 → (∀ t ∈ Ico 0 R, 0 < U t) →
        ∀ t ∈ Icc 0 R, U t ≤ a → M < Y t := by
  obtain ⟨A,hA⟩ := unit_ratio ha hg hf hpos
  let c := Real.exp (-(α+α))
  have hc : 0 < c := Real.exp_pos _
  have hcont : ContinuousAt (fun s => (s * Real.exp K) ^ m * M ^ m) 0 :=
    ((continuousAt_id.mul continuousAt_const).pow _).mul continuousAt_const
  have hsmall : ((0:ℝ) * Real.exp K) ^ m * M ^ m < c / 2^(m+1) := by
    simp only [zero_mul, zero_pow hm.ne']
    positivity
  have hn : {s : ℝ | (s * Real.exp K) ^ m * M ^ m < c / 2^(m+1)} ∈ 𝓝[≥] 0 :=
    mem_nhdsWithin_of_mem_nhds (hcont.eventually (gt_mem_nhds hsmall))
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hn
  refine ⟨min 1 r,lt_min zero_lt_one hr,max A (a+2),?_⟩
  intro k hkr U Y h hb R hR hRr hzero hu x hx hxa
  have hx1 := hx.2.trans (hRr.trans (min_le_left _ _))
  have hxr := hx.2.trans (hRr.trans (min_le_right _ _))
  have hs : weight k x ≤ x * Real.exp K := by
    have hle : k*x ≤ K := (mul_le_mul_of_nonneg_right hkr.2 hx.1).trans
      (mul_le_of_le_one_right hk.le hx1)
    exact (Spectral.weight_le_exp hkr.1 x).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hx.1)
  obtain ⟨hb',hforce⟩ := hA _ ((le_max_left _ _).trans hb)
  have hba : a+2 ≤ U 0 := (le_max_right _ _).trans hb
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hR.le (h.cu.mono Icc_subset_Ici_self)
    (show U 0 - 1 ∈ Icc (U R) (U 0) from ⟨hzero.trans_le hb'.le, sub_le_self _ zero_le_one⟩)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro hz
    rw [← hz] at he
    linarith only [he])
  have hd := Existence.strict_decrease h (weight_cont k).continuousOn (fun _ hs => weight_pos k hkr.1 _ hs) hu
  have htx : t < x := by
    by_contra! hle
    have hle' := hd.antitoneOn hx ht hle
    linarith only [hba,hxa,he,hle']
  have hdrop := drop_flux hkr.1 hp h hu ht0 ht.2 he hc (he.symm ▸ hb') (by rw [he]; exact hforce)
  obtain ⟨z,hz,he'⟩ := critical_secant hp h hu ht.1 htx hx.2
  have hz0 := ht0.trans hz.1
  have hmon : weight k t ^ m * Y t ^ m ≤ weight k x ^ m * Y x ^ m := by
    rw [← sub_nonneg, he']
    exact (mul_pos (mul_pos (pow_pos (weight_pos k hkr.1 _ hz0) _)
      (h.fpos _ (hu z ⟨hz0.le, hz.2.trans_le hx.2⟩))) (sub_pos.mpr htx)).le
  have hbound : (x * Real.exp K) ^ m * M ^ m < c / 2^(m+1) := hr' ⟨hx.1,hxr⟩
  by_contra! hle
  have hY := h.nonneg x hx.1
  have hs0 := weight_pos k hkr.1 _ (ht0.trans htx)
  exact (not_le_of_gt hbound) ((hdrop.trans hmon).trans
    (mul_le_mul (pow_le_pow_left₀ hs0.le hs m) (pow_le_pow_left₀ hY hle m)
      (pow_nonneg hY _) (pow_nonneg (hs0.le.trans hs) _)))

end PLaplace.Phase.Ranged
