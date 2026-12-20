module

public import PLaplaceCombined

/-!
# The positive Euclidean critical branch

The critical source obtained by dilating a sequence of nonlinearities
admits an explicit entire radial solution. Its weighted outward flux is
r^n/n times a negative power of the base of the critical profile.
-/

@[expose] public section

noncomputable section
namespace PLaplace.CriticalBubble
open Set Filter Topology

def profileSpeed (n p r : ℝ) : ℝ :=
  (1/n) ^ (1/(p-1)) * r ^ (p/(p-1)-1) * base n p 1 1 r ^ (-(n/p))

section Speed
variable {n p r : ℝ}

private theorem exponent_pos (hp : 1 < p) : 0 < p/(p-1) - 1 := by
  rw [sub_pos, lt_div_iff₀ (sub_pos.mpr hp)]
  linarith

theorem profileSpeed_zero (n : ℝ) (hp : 1 < p) : profileSpeed n p 0 = 0 := by
  rw [profileSpeed, Real.zero_rpow (exponent_pos hp).ne', mul_zero, zero_mul]

theorem profileSpeed_pos (hp : 1 < p) (hn : p < n) (hr : 0 < r) :
    0 < profileSpeed n p r := by
  have hn' := (zero_lt_one.trans hp).trans hn
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hn') _)
    (Real.rpow_pos_of_pos hr _))
    (Real.rpow_pos_of_pos (base_pos hp hn zero_lt_one zero_lt_one hr.le) _)

theorem profileSpeed_continuous (hp : 1 < p) (hn : p < n) :
    ContinuousOn (profileSpeed n p) (Ici 0) := by
  have hq := exponent_pos hp
  have hc : Continuous (base n p 1 1) :=
    continuous_const.add (continuous_const.mul
      (continuous_id.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p/(p-1)))))
  exact ((continuous_const.mul
    (continuous_id.rpow_const (p := p/(p-1)-1) (fun _ => Or.inr hq.le))).continuousOn.mul
      (hc.continuousOn.rpow_const (fun _ hr =>
        Or.inl (base_pos hp hn zero_lt_one zero_lt_one hr).ne')))

theorem profileSpeed_deriv (hp : 1 < p) (hn : p < n) (hr : 0 ≤ r) :
    HasDerivAt (profile n p 1 1) (-(profileSpeed n p r)) r := by
  have hp' := zero_lt_one.trans hp
  have hd := sub_pos.mpr hp
  have hnp := sub_pos.mpr hn
  have hb := base_pos hp hn zero_lt_one zero_lt_one hr
  have hscale : (n-p)/(p-1) * scale n p 1 1 = (1/n) ^ (1/(p-1)) := by
    rw [scale, Real.one_rpow, mul_one, ← mul_assoc, div_mul_div_comm,
      mul_comm (p-1) (n-p), div_self (mul_ne_zero hnp.ne' hd.ne'),one_mul]
  have he : -(n/p) = -((n-p)/p) - 1 := by field_simp; ring
  refine (profile_deriv hp hn zero_lt_one zero_lt_one hr).congr_deriv ?_
  rw [profileSpeed, hscale, he, Real.rpow_sub_one hb.ne', profile]
  ring

theorem profileSpeed_power (hp : 1 < p) (hn : p < n) (hr : 0 ≤ r) :
    profileSpeed n p r ^ (p-1) = (1/n) * r * base n p 1 1 r ^ (-(n/p)*(p-1)) := by
  have hn' := (zero_lt_one.trans hp).trans hn
  have ht := one_div_pos.mpr hn'
  have hb := base_pos hp hn zero_lt_one zero_lt_one hr
  have he : (p/(p-1)-1) * (p-1) = 1 := by
    rw [sub_mul, div_mul_cancel₀ _ (sub_pos.mpr hp).ne']
    ring
  rw [profileSpeed,
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hr _))
      (Real.rpow_nonneg hb.le _),
    Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hr _),
    ← Real.rpow_mul ht.le, ← Real.rpow_mul hr, ← Real.rpow_mul hb.le,
    div_mul_cancel₀ _ (sub_pos.mpr hp).ne', he, Real.rpow_one, Real.rpow_one]

private theorem profile_source (hp : 1 < p) (hn : p < n) (hr : 0 ≤ r) :
    profile n p 1 1 r ^ (n*p/(n-p)-1) =
      base n p 1 1 r ^ (-(n/p)*(p-1)-1) := by
  have hp' := zero_lt_one.trans hp
  have hnp := sub_pos.mpr hn
  have hb := base_pos hp hn zero_lt_one zero_lt_one hr
  have he : -((n-p)/p) * (n*p/(n-p)-1) = -(n/p)*(p-1)-1 := by field_simp; ring
  rw [profile,one_mul,← Real.rpow_mul hb.le,he]

end Speed

variable {n : ℕ} {p r : ℝ}

theorem profile_flux (hp : 1 < p) (hn : p < (n:ℝ)) (hr : 0 < r) :
    HasDerivAt (fun t => t ^ (n-1) * profileSpeed n p t ^ (p-1))
      (r ^ (n-1) * profile n p 1 1 r ^ ((n:ℝ)*p/((n:ℝ)-p)-1)) r := by
  have hn' := (zero_lt_one.trans hp).trans hn
  have hn0 : 0 < n := Nat.cast_pos.mp hn'
  have hp' := zero_lt_one.trans hp
  have hdp := sub_pos.mpr hp
  let α := -((n:ℝ)/p)*(p-1)
  let k := p/(p-1)
  let d := scale n p 1 1
  let B := base n p 1 1
  have hb : 0 < B r := base_pos hp hn zero_lt_one zero_lt_one hr.le
  have hbase : HasDerivAt B (d * (k * r ^ (k-1))) r :=
    ((Real.hasDerivAt_rpow_const (x := r) (p := k) (Or.inl hr.ne')).const_mul d).const_add 1
  have hs : HasDerivAt (fun t : ℝ => t^n/(n:ℝ)) (r^(n-1)) r := by
    exact ((hasDerivAt_pow n r).div_const (n:ℝ)).congr_deriv
      (mul_div_cancel_left₀ _ hn'.ne')
  have he (t : ℝ) : t ^ (n-1) * t = t ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn0]
  have hder := hs.mul (hbase.rpow_const (p := α) (Or.inl hb.ne'))
  have hflux := hder.congr_of_eventuallyEq
    (f₁ := fun t : ℝ => t ^ (n-1) * profileSpeed n p t ^ (p-1)) (by
      filter_upwards [lt_mem_nhds hr] with t ht
      rw [profileSpeed_power hp hn ht.le]
      change t ^ (n-1) * (1/(n:ℝ)*t*B t^α) = t ^ n/(n:ℝ) * B t^α
      rw [← he t]
      ring)
  refine hflux.congr_deriv ?_
  rw [profile_source hp hn hr.le]
  change r^(n-1) * B r^α + r^n/(n:ℝ) * (d * (k * r^(k-1)) * α * B r^(α-1)) =
    r^(n-1) * B r^(α-1)
  have hα : α * k = -(n:ℝ) := by
    rw [show α * k = -((n:ℝ)/p) * ((p-1) * (p/(p-1))) from mul_assoc _ _ _,
      mul_div_cancel₀ _ hdp.ne', neg_mul, div_mul_cancel₀ _ hp'.ne']
  have hpow : B r^α = B r^(α-1) * B r := by
    rw [Real.rpow_sub_one hb.ne', div_mul_cancel₀ _ hb.ne']
  have hrad : r^(k-1) * r = r^k := by
    rw [Real.rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne']
  calc
    _ = r^(n-1) * B r^(α-1) * (B r + (α*k)/(n:ℝ)*d*(r^(k-1)*r)) := by
      rw [hpow, ← he r]
      ring
    _ = _ := by
      rw [hα,neg_div, div_self hn'.ne', hrad, show B r = 1 + d*r^k from rfl]
      ring

/-- The critical bubble with height and source coefficient one solves
the Euclidean radial equation at every positive radius. -/
theorem profile_branch (hp : 1 < p) (hn : p < (n:ℝ)) :
    InitialBranch (n-1) p id (fun s : ℝ => s ^ ((n:ℝ)*p/((n:ℝ)-p)-1))
      (profile n p 1 1) (profileSpeed n p) := by
  have hn1 : 1 < n := by exact_mod_cast hp.trans hn
  have hq : 0 < (n:ℝ)*p/((n:ℝ)-p)-1 := by
    rw [sub_pos,lt_div_iff₀ (sub_pos.mpr hn)]
    nlinarith [mul_pos ((zero_lt_one.trans hp).trans hn) (sub_pos.mpr hp)]
  refine ⟨Nat.sub_pos_of_lt hn1, hp, profile_pos hp hn zero_lt_one zero_lt_one le_rfl,
    ?_, profileSpeed_zero n hp, ?_, profileSpeed_continuous hp hn,
    (fun _ hr _ => profileSpeed_deriv hp hn hr.le), (fun _ hr _ => profile_flux hp hn hr),
    (fun _ hs => Real.rpow_pos_of_pos hs _), ?_, ?_⟩
  · intro t ht
    rcases ht.eq_or_lt with h0|ht
    · rw [← h0, profileSpeed_zero n hp]
    exact (profileSpeed_pos hp hn ht).le
  · exact fun t ht => (profileSpeed_deriv hp hn ht).continuousAt.continuousWithinAt
  · exact fun _ hs _ _ hst => Real.rpow_le_rpow (le_of_lt hs) hst hq.le
  exact (continuous_id.rpow_const (fun _ => Or.inr hq.le)).continuousOn

theorem profile_entire (hp : 1 < p) (hn : p < (n:ℝ)) :
    Radial (n-1) p id (fun s : ℝ => s ^ ((n:ℝ)*p/((n:ℝ)-p)-1))
      (profile n p 1 1) (profileSpeed n p) :=
  (profile_branch hp hn).entire (fun _ ht => profile_pos hp hn zero_lt_one zero_lt_one ht)

end PLaplace.CriticalBubble
