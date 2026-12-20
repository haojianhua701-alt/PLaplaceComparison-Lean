module

public import PLaplaceApplications

@[expose] public section

/-!
# Scaling of a power source in the radial comparison problem

Changing central height by a factor a changes the curvature parameter
by a factor σ = a^(d/p). The same transformation rescales the speed by
aσ. Applying it again with the reciprocal height proves equality of the
admissible sets after rescaling, including their greatest elements.
-/

noncomputable section
namespace PLaplace.Phase
open Set Filter Topology Flux Hyperbolic Existence

variable {m : ℕ} {p K k d a b r r₁ r₂ : ℝ} {U Y : ℝ → ℝ}

private theorem power_area (K σ t : ℝ) (hK : 0 < K) (hσ : 0 < σ) :
    S (σ*K) t = S K (σ*t) / σ := by
  rw [S,S,show σ*K*t = K*(σ*t) by ring]
  field_simp

private theorem power_coefficient (hp : 1 < p) (ha : 0 < a) (d : ℝ) :
    let σ := a ^ (d/p)
    (a*σ) ^ (p-1) * σ = a ^ (p-1+d) := by
  have hσ := Real.rpow_pos_of_pos ha (d/p)
  dsimp only
  rw [Real.mul_rpow ha.le hσ.le,mul_assoc,← Real.rpow_add_one hσ.ne',
    sub_add_cancel,← Real.rpow_mul ha.le,div_mul_cancel₀ _ (zero_lt_one.trans hp).ne',
    Real.rpow_add ha (p-1) d]

/-- Scaling the whole branch. The flux is differentiated only at
positive radii, while the initial conditions include the pole. -/
theorem power_rescale (h : Radial m p (S K) (fun s => s ^ (p-1+d)) U Y)
    (hK : 0 < K) (ha : 0 < a) :
    let σ := a ^ (d/p)
    Radial m p (S (σ*K)) (fun s => s ^ (p-1+d))
      (fun t => a * U (σ*t)) (fun t => a*σ * Y (σ*t)) := by
  let σ := a ^ (d/p)
  have hσ : 0 < σ := Real.rpow_pos_of_pos ha _
  have haσ := mul_pos ha hσ
  have hmap : MapsTo (fun t : ℝ => σ*t) (Ici 0) (Ici 0) :=
    fun _ ht => mul_nonneg hσ.le ht
  have hc : Continuous (fun t : ℝ => σ*t) := continuous_const.mul continuous_id
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => σ*r) σ t := hasDerivAt_const_mul σ
  have he : (a*σ) ^ (p-1) * σ = a ^ (p-1+d) := power_coefficient h.hp ha d
  refine ⟨h.hm,h.hp,?_,?_,?_,?_,?_,?_,?_,h.fpos,h.fmono,h.fc⟩
  · exact fun t ht => mul_pos ha (h.pos _ (hmap ht))
  · exact fun t ht => mul_nonneg haσ.le (h.nonneg _ (hmap ht))
  · simp [h.pole]
  · exact continuousOn_const.mul (h.cu.comp hc.continuousOn hmap)
  · exact continuousOn_const.mul (h.cy.comp hc.continuousOn hmap)
  · intro t ht
    refine (((h.du _ (mul_pos hσ ht)).comp t (hd t)).const_mul a).congr_deriv ?_
    dsimp only [σ]
    ring
  intro t ht
  have hflux := ((h.flux _ (mul_pos hσ ht)).comp t (hd t)).const_mul
    ((a*σ) ^ (p-1) / σ^m)
  have hcoeff : S (σ*K) t ^ m * (a*U (σ*t)) ^ (p-1+d) =
      (a*σ) ^ (p-1) / σ^m * (S K (σ*t) ^ m * U (σ*t) ^ (p-1+d) * σ) := by
    rw [power_area K σ _ hK hσ,div_pow,Real.mul_rpow ha.le (h.pos _ (mul_pos hσ ht).le).le,← he]
    ring
  change HasDerivAt (fun r => S (σ*K) r ^ m * (a*σ*Y (σ*r))^(p-1))
    (S (σ*K) t ^ m * (a*U (σ*t)) ^ (p-1+d)) t
  rw [hcoeff]
  apply hflux.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with r hr
  change S (σ*K) r ^ m * (a*σ*Y (σ*r))^(p-1) =
    (a*σ) ^ (p-1) / σ^m * (S K (σ*r) ^ m * Y (σ*r) ^ (p-1))
  rw [power_area K σ _ hK hσ,div_pow,Real.mul_rpow haσ.le (h.nonneg _ (mul_pos hσ hr).le)]
  ring

private theorem power_admissible_forward (hK : 0 < K) (ha : 0 < a)
    (hb : b ∈ admissible m p (fun s => s ^ (p-1+d)) K) :
    a*b ∈ admissible m p (fun s => s ^ (p-1+d)) (a ^ (d/p) * K) := by
  obtain ⟨U,Y,hU,rfl⟩ := hb
  rw [weight_hyperbolic hK] at hU
  have hσ := Real.rpow_pos_of_pos ha (d/p)
  refine ⟨(fun t => a * U (a ^ (d/p)*t)),
    (fun t => a*a ^ (d/p)*Y (a ^ (d/p)*t)),?_,?_⟩
  · rw [weight_hyperbolic (mul_pos hσ hK)]
    exact power_rescale hU hK ha
  · simp only [mul_zero]

/-- Both directions of admissibility follow from scaling actual solutions. -/
theorem power_admissible_iff (hK : 0 < K) (ha : 0 < a) :
    a*b ∈ admissible m p (fun s => s ^ (p-1+d)) (a ^ (d/p) * K) ↔
      b ∈ admissible m p (fun s => s ^ (p-1+d)) K := by
  refine ⟨fun hb => ?_,power_admissible_forward hK ha⟩
  have hσ := Real.rpow_pos_of_pos ha (d/p)
  have hh := power_admissible_forward (mul_pos hσ hK) (inv_pos.mpr ha) hb
  rwa [Real.inv_rpow ha.le,inv_mul_cancel_left₀ ha.ne',inv_mul_cancel_left₀ hσ.ne'] at hh

theorem power_greatest (hK : 0 < K) (ha : 0 < a)
    (hmax : IsGreatest (admissible m p (fun s => s ^ (p-1+d)) K) b) :
    IsGreatest (admissible m p (fun s => s ^ (p-1+d)) (a ^ (d/p) * K)) (a*b) := by
  refine ⟨(power_admissible_iff hK ha).mpr hmax.1,?_⟩
  intro c hc
  have hmem : c/a ∈ admissible m p (fun s => s ^ (p-1+d)) K := by
    apply (power_admissible_iff hK ha).mp
    rwa [mul_div_cancel₀ _ ha.ne']
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp (hmax.2 hmem)

/-- For a given curvature ratio, the largest height scales by its p/d power. -/
theorem power_greatest_curvature (hp : 1 < p) (hd : 0 < d) (hK : 0 < K) (hk : 0 < k)
    (hmax : IsGreatest (admissible m p (fun s => s ^ (p-1+d)) K) b) :
    IsGreatest (admissible m p (fun s => s ^ (p-1+d)) k) ((k/K) ^ (p/d) * b) := by
  have hσ := div_pos hk hK
  have hm := power_greatest hK (Real.rpow_pos_of_pos hσ (p/d)) hmax
  have hp' := zero_lt_one.trans hp
  rwa [← Real.rpow_mul hσ.le,show p/d*(d/p) = 1 by field_simp,Real.rpow_one,
    div_mul_cancel₀ _ hK.ne'] at hm

/-- The height and speed factors at corresponding radii. -/
theorem power_scaled_value (U Y : ℝ → ℝ) (r d p : ℝ) (ha : 0 < a) :
    let σ := a ^ (d/p)
    let V := fun t => a * U (σ*t)
    let W := fun t => a*σ * Y (σ*t)
    V (r/σ) = a * U r ∧ W (r/σ) = a ^ (1+d/p) * Y r := by
  have hσ := Real.rpow_pos_of_pos ha (d/p)
  dsimp only
  rw [mul_div_cancel₀ _ hσ.ne',Real.rpow_add ha 1,Real.rpow_one]
  exact ⟨rfl,rfl⟩

/-- Scaling as a function of height rather than radius, including the
central height where the speed vanishes. -/
theorem power_scaled_phase (h : Radial m p (S K) (fun s => s ^ (p-1+d)) U Y)
    (hK : 0 < K) (ha : 0 < a) (hr : 0 ≤ r) :
    let σ := a ^ (d/p)
    let V := fun t => a * U (σ*t)
    let W := fun t => a*σ * Y (σ*t)
    P V W p (a * U r) = (a*σ) ^ p * P U Y p (U r) := by
  have hσ := Real.rpow_pos_of_pos ha (d/p)
  have hc := power_rescale h hK ha
  have hx := phase_value hc (mul_pos hσ hK) (div_nonneg hr hσ.le)
  dsimp only at hx ⊢
  rw [mul_div_cancel₀ _ hσ.ne',Real.mul_rpow (mul_pos ha hσ).le (h.nonneg _ hr)] at hx
  rw [phase_value h hK hr]
  exact hx

/-- Produce the two profiles at matching heights used in the strict
speed comparison. The second profile is itself a greatest-height branch. -/
theorem power_scaled_pair (h : Radial m p (S K) (fun s => s ^ (p-1+d)) U Y)
    (hK : 0 < K) (hd : 0 < d)
    (hmax : IsGreatest (admissible m p (fun s => s ^ (p-1+d)) K) (U 0))
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) :
    let a := U r₁ / U r₂
    let σ := a ^ (d/p)
    let V := fun t => a * U (σ*t)
    let W := fun t => a*σ * Y (σ*t)
    let t := r₂/σ
    1 < σ ∧ K < σ*K ∧ Radial m p (S (σ*K)) (fun s => s ^ (p-1+d)) V W ∧
    IsGreatest (admissible m p (fun s => s ^ (p-1+d)) (σ*K)) (V 0) ∧
    0 ≤ t ∧ U r₁ = V t ∧ W t = a ^ (1+d/p) * Y r₂ := by
  have hr₂ := hr₁.trans hr₁₂.le
  have h2 := h.pos r₂ hr₂
  have ha : 1 < U r₁ / U r₂ := (one_lt_div h2).mpr (decreasing h hK hr₁ hr₂ hr₁₂)
  have ha' := zero_lt_one.trans ha
  have hσ := Real.one_lt_rpow ha (div_pos hd (zero_lt_one.trans h.hp))
  have hσ' := zero_lt_one.trans hσ
  obtain ⟨hV,hW⟩ := power_scaled_value U Y r₂ d p ha'
  refine ⟨hσ,lt_mul_of_one_lt_left hK hσ,power_rescale h hK ha',?_,
    div_nonneg hr₂ hσ'.le,?_,hW⟩
  · simpa only [mul_zero] using power_greatest hK ha' hmax
  · exact (hV.trans (div_mul_cancel₀ _ h2.ne')).symm

/-- At identical heights the comparison of the two speeds is precisely
the strict inequality for the normalized speed on the original branch. -/
theorem power_speed_ratio_iff {s t X Y : ℝ} (hs : 0 < s) (ht : 0 < t) (d p : ℝ) :
    X / s ^ (1+d/p) < Y / t ^ (1+d/p) ↔ X < (s/t) ^ (1+d/p) * Y := by
  have h₁ := Real.rpow_pos_of_pos hs (1+d/p)
  have h₂ := Real.rpow_pos_of_pos ht (1+d/p)
  rw [div_lt_div_iff₀ h₁ h₂,Real.div_rpow hs.le ht.le,div_mul_eq_mul_div,
    lt_div_iff₀ h₂,mul_comm Y]

end PLaplace.Phase
