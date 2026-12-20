module

public import PLaplaceComparison.ProfilePullback
public import PLaplaceComparison.Weights

@[expose] public section


/-!
# The logarithmic area derivative for the radial comparison

A decreasing profile determines its comparison coefficient through the
radial flux equation. The same computation works at zero curvature.
-/
namespace PLaplace.Normal.LocalData
open Filter Topology Existence Flux

private theorem weight_deriv {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    HasDerivAt (weight k) (C k t) t := by
  rcases hk.eq_or_lt with he | hp
  · rw [← he,weight_flat]
    simpa [C] using hasDerivAt_id t
  rw [weight_hyperbolic hp]
  exact s_deriv hp t

private theorem cosh_deriv {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    HasDerivAt (C k) (k^2 * weight k t) t := by
  rcases hk.eq_or_lt with he | hp
  · rw [← he]
    have heq : C 0 = fun _ => 1 := by funext x; simp [C]
    rw [heq]
    simpa using hasDerivAt_const t (1:ℝ)
  rw [weight_hyperbolic hp]
  exact c_deriv hp t

private theorem area_deriv {m : ℕ} {k t : ℝ}
    (hm : 0 < m) (hk : 0 ≤ k) (ht : 0 < t) :
    HasDerivAt (fun s => weight k s ^ m)
      ((m:ℝ) * (C k t / weight k t) * weight k t ^ m) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := (weight_deriv hk t).fun_pow (m + 1)
  convert h using 1
  rw [Nat.add_sub_cancel,pow_succ]
  have hs := weight_pos k hk t ht
  field_simp

private theorem abs_speed_deriv {p t : ℝ} {U : ℝ → ℝ}
    (hu : ContDiffAt ℝ 1 (deriv U) t) (ha : deriv U t < 0) :
    HasDerivAt (fun s => |deriv U s| ^ (p-1))
      ((p-1) * deriv (deriv U) t / deriv U t * |deriv U t|^(p-1)) t := by
  have hh : HasDerivAt (fun s => |deriv U s|) (-deriv (deriv U) t) t := by
    apply (hu.differentiableAt (by norm_num)).hasDerivAt.neg.congr_of_eventuallyEq
    exact (hu.continuousAt.eventually (gt_mem_nhds ha)).mono fun _ hs => abs_of_neg hs
  convert hh.rpow_const (p := p-1) (Or.inl (abs_pos.mpr ha.ne).ne') using 1
  rw [Real.rpow_sub_one (abs_pos.mpr ha.ne).ne' (p-1),abs_of_neg ha]
  field_simp [ha.ne]

theorem radial_rate_near {m : ℕ} {p k r : ℝ} {U f : ℝ → ℝ}
    (hm : 0 < m) (hk : 0 ≤ k) (hr : 0 < r)
    (hu : ContDiffAt ℝ 3 U r) (ha : deriv U r < 0)
    (he : ∀ᶠ t in 𝓝 r, HasDerivAt (fun s => weight k s ^ m * |deriv U s| ^ (p-1))
      (weight k t ^ m * f (U t)) t) :
    rate p U f =ᶠ[𝓝 r] fun t => (m:ℝ) * (C k t / weight k t) := by
  have hdu : ContDiffAt ℝ 2 (deriv U) r := part_regularAt (n := 2) hu 1
  have hd : ContDiffAt ℝ 1 (deriv U) r := hdu.of_le (by norm_num)
  filter_upwards [he,hd.eventually (by simp),hd.continuousAt.eventually
    (gt_mem_nhds ha),lt_mem_nhds hr] with t hflux hdt hat ht
  have ha' := area_deriv hm hk ht
  have hs := abs_speed_deriv (p := p) hdt hat
  have hf := hflux.unique (ha'.mul hs)
  have hw := pow_pos (weight_pos k hk t ht) m
  have hy := Real.rpow_pos_of_pos (abs_pos.mpr hat.ne) (p-1)
  unfold rate source
  rw [sub_eq_iff_eq_add,div_eq_iff hy.ne']
  apply mul_left_cancel₀ hw.ne'
  rw [hf]
  ring

theorem radial_rate {m : ℕ} {p k r : ℝ} {U f : ℝ → ℝ}
    (hm : 0 < m) (hk : 0 ≤ k) (hr : 0 < r)
    (hu : ContDiffAt ℝ 3 U r) (ha : deriv U r < 0)
    (he : ∀ᶠ t in 𝓝 r, HasDerivAt (fun s => weight k s ^ m * |deriv U s| ^ (p-1))
      (weight k t ^ m * f (U t)) t) :
    deriv (rate p U f) r + (rate p U f r)^2/(m:ℝ) = (m:ℝ)*k^2 := by
  have hs := weight_pos k hk r hr
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h := radial_rate_near hm hk hr hu ha he
  have hd := ((cosh_deriv hk r).fun_div (weight_deriv hk r) hs.ne').const_mul (m:ℝ)
  rw [h.deriv_eq,h.eq_of_nhds,hd.deriv]
  field_simp
  ring

end PLaplace.Normal.LocalData
