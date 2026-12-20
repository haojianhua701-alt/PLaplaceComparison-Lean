module

public import ConformalNormal
public import ConformalFactors

@[expose] public section
/-! # Pointwise estimates for the conformal metrics -/
noncomputable section
namespace PLaplace.Normal.LocalData
open Set Filter Topology MeasureTheory Measure Flux Hyperbolic Existence Conformal
open scoped Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {O : Set E}
  (d : LocalData ι E) {p K : ℝ} {ω U Y f : ℝ → ℝ}

local notation "N" => (Fintype.card (Option ι) : ℝ)

/-- With vanishing radial term, nondecrease of the normal curvature at a
regular point is equivalent to the sharp gradient inequality at that
point. Neither side is assumed. -/
theorem weak_normal_order_iff_gradient (hn : 2 < N)
    (h : Radial (Fintype.card ι) p (S K) f U Y) (hk : 0 < K) (ht : 0 < d.V d.x)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hO : O ∈ 𝓝 d.x)
    (hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y)
    (he : d.WeakOn μ p (U ∘ d.V) f O) (hω : ContDiffAt ℝ 2 ω (d.V d.x))
    (hd : deriv ω (d.V d.x) < 0)
    (hr : radial N p ((N-1)*(C K (d.V d.x) / S K (d.V d.x)))
      (deriv ω (d.V d.x)) (deriv (deriv ω) (d.V d.x)) = 0) :
    d.schoutenNormal p ≤ Real.exp (2*ω (d.V d.x)) * d.rescaledNormal p (ω ∘ d.V) ↔
      d.Q (U ∘ d.V) d.x ≤ (Y (d.V d.x))^2 := by
  obtain ⟨_,_,hB,_⟩ := profile_coefficients h hk ht hf
  have hchange := d.weak_normal_change hn h hk ht hf hO hsy he hω
  rw [show (Fintype.card ι:ℝ) = N-1 by simp,Conformal.change,hr,
    neg_zero,zero_mul,zero_sub,← neg_mul,← neg_mul] at hchange
  have hu : ContDiffAt ℝ 1 U (d.V d.x) := (profile_smooth h hk ht hf).of_le (by norm_num)
  have hg : d.Q (U ∘ d.V) d.x = (Y (d.V d.x))^2 * d.W d.x := by
    rw [d.q_comp (d.hv.of_le (by norm_num)) hu,(h.du _ ht).deriv,neg_sq]
    rfl
  have hp : 0 < p := zero_lt_one.trans h.hp
  have hle := Real.rpow_le_rpow_iff d.w_pos.le zero_le_one (half_pos hp)
  rw [Real.one_rpow] at hle
  rw [← sub_nonneg,hchange,mul_nonneg_iff_of_pos_left (mul_pos (neg_pos.mpr hd) hB),
    gap_factor _ _ d.w_pos,mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos d.w_pos _),
    sub_nonneg,hle,hg]
  have hY := sq_pos_of_pos (speed_pos h hk ht)
  constructor
  · intro hw
    exact (mul_le_mul_of_nonneg_left hw hY.le).trans_eq (mul_one _)
  · intro hw
    by_contra! hlt
    have ha := mul_lt_mul_of_pos_left hlt hY
    rw [mul_one] at ha
    exact ha.not_ge hw

/-- Local implication of the sharp gradient bound. The normal curvature
and the first two derivatives of the conformal factor are evaluated at
the given point. Equality implies saturation of the gradient estimate. -/
theorem weak_complete_factor (hn : 2 < N)
    (h : Radial (Fintype.card ι) p (S K) f U Y) (hk : 0 < K) (ht : 0 < d.V d.x)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hO : O ∈ 𝓝 d.x)
    (hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y)
    (he : d.WeakOn μ p (U ∘ d.V) f O) (hw : d.W d.x ≤ 1)
    (hω : ContDiffOn ℝ 2 ω (Ioi 0))
    (hr : ∀ x, 0 < x → radial N p ((N-1)*(C K x / S K x)) (deriv ω x)
      (deriv (deriv ω) x) ≤ 0)
    (hdiv : ∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x)) :
    let t := d.V d.x
    let δ := Real.exp (2*ω t) * d.rescaledNormal p (ω ∘ d.V) - d.schoutenNormal p
    let B := source p U f t
    let D := -deriv ω t * B * (d.W d.x)^(1-p/2) * (1-(d.W d.x)^(p/2))
    0 ≤ D ∧ D ≤ δ ∧
      (δ = 0 ↔ d.W d.x = 1 ∧ radial N p ((N-1)*(C K t / S K t)) (deriv ω t)
        (deriv (deriv ω) t) = 0) ∧
      ((3*N-4)/(2*N-3) ≤ p → p ≤ N →
        (∀ i, -(N-1) * K^2 ≤ d.coordinateRicci i i d.x) →
        let A := -((N+p-2)/2*K^2) / Real.exp (2*ω t)
        A ≤ d.rescaledNormal p (ω ∘ d.V) ∧
        (d.rescaledNormal p (ω ∘ d.V) = A → d.W d.x = 1)) := by
  have hd := factor_negative hk h.hp ht hω hr hdiv
  obtain ⟨_,_,hB,_⟩ := profile_coefficients h hk ht hf
  have hchange := d.weak_normal_change hn h hk ht hf hO hsy he
    (hω.contDiffAt (Ioi_mem_nhds ht))
  rw [show (Fintype.card ι:ℝ) = N-1 by simp] at hchange
  have hp : 0 < p := zero_lt_one.trans h.hp
  obtain ⟨h₁,h₂⟩ := normal_comparison hp d.w_pos hw hB hd (hr _ ht)
  rw [gap_factor _ _ d.w_pos,← mul_assoc] at h₁ h₂
  refine ⟨h₁,h₂.trans_eq hchange.symm,?_,?_⟩
  · rw [hchange]
    exact normal_equality hp d.w_pos hw hB hd (hr _ ht)
  · intro hpp hpn hRic
    obtain ⟨h₃,h₄⟩ := absolute_comparison hp d.w_pos hw hB hd (hr _ ht) (Real.exp_pos _)
      (d.schouten_lower hn hpp hpn hRic) hchange
    exact ⟨h₃,fun hx => (h₄ hx).1⟩

/-- The minimum and its equality characterization for the hemisphere.
The last clause is the threshold case of the lower bound. -/
theorem weak_hemisphere (hn : 2 < N)
    (h : Radial (Fintype.card ι) p (S K) f U Y) (hk : 0 < K) (ht : 0 < d.V d.x)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hO : O ∈ 𝓝 d.x)
    (hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y)
    (he : d.WeakOn μ p (U ∘ d.V) f O) (hw : d.W d.x ≤ 1)
    (hp : 2 < p) (hpn : p ≤ N)
    (hRic : ∀ i, -(N-1) * K^2 ≤ d.coordinateRicci i i d.x) :
    let t := d.V d.x
    let κ := (N+p-2)/2*K^2
    let a := K^2 * S K t / C K t * source p U f t
    let r := (1 / C K t)^2
    let b := κ*(1+r)
    let x := minimizer p a b
    let m := sphere p a b x
    let A := d.rescaledNormal p (hemisphereLog K ∘ d.V)
    (0 < x ∧ x ≤ 1 ∧ ∀ y : ℝ, 0 < y → y ≤ 1 → m ≤ sphere p a b y) ∧
      m ≤ r * (A-κ) ∧
      (r * (A-κ) = m ↔ d.schoutenNormal p = -κ ∧ d.W d.x = x) ∧
      (2*b ≤ p*a → κ ≤ A ∧ (A = κ → d.W d.x = 1)) := by
  obtain ⟨hd,hq,hr,hω,hρ,h₁,h₂⟩ := hemisphere_derivatives hk ht
  obtain ⟨_,_,hB,_⟩ := profile_coefficients h hk ht hf
  have hchange := d.weak_normal_change hn h hk ht hf hO hsy he hω
  rw [show (Fintype.card ι:ℝ) = N-1 by simp,hρ,h₁,h₂] at hchange
  have hpp : (3*N-4)/(2*N-3) ≤ p := by
    refine le_trans ?_ hp.le
    rw [div_le_iff₀ (by linarith only [hn] : 0 < 2*N-3)]
    linarith only [hn]
  have hA := d.schouten_lower hn hpp hpn hRic
  obtain ⟨hbound,heq⟩ := hemisphere_bound hp hd hB d.w_pos hw hq hr
    (neg_le_iff_add_nonneg.mp hA) hchange
  intro t κ a r b x m A
  have ha : 0 < a := mul_pos hd hB
  obtain ⟨hx,hx',hm⟩ := sphere_minimum (b := b) hp ha
  refine ⟨⟨hx,hx',fun y hy hy' => (hm y hy hy').1⟩,hbound,heq,?_⟩
  intro hc
  have hx1 : x = 1 := ite_eq_left hc
  have hm0 : m = 0 := by unfold m; rw [hx1,sphere_one]
  have hr' : 0 < r := (Real.exp_pos _).trans_eq hρ
  have hA' : 0 ≤ r * (A - κ) := hm0.ge.trans hbound
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right hA' hr'),?_⟩
  intro ha'
  have h₃ : r * (A - κ) = m := by rw [ha',sub_self,mul_zero,hm0]
  exact (heq.mp h₃).2.trans hx1

/-- Relative normal curvature for the ball, with its equality criterion.
No Ricci bound is needed for this relative comparison. -/
theorem weak_ball (hn : 2 < N)
    (h : Radial (Fintype.card ι) p (S K) f U Y) (hk : 0 < K) (ht : 0 < d.V d.x)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hO : O ∈ 𝓝 d.x)
    (hsy : ∀ᶠ y in 𝓝 d.x, ∀ i j, d.G i j y = d.G j i y)
    (he : d.WeakOn μ p (U ∘ d.V) f O) (hw : d.W d.x ≤ 1)
    (hp : p ≤ 2) {T : ℝ} (hT : d.V d.x < T) :
    let t := d.V d.x
    let κ := (N+p-2)/2*K^2
    let r := (Real.sinh (K*T) / (C K T - C K t))^2
    let A := d.rescaledNormal p (ballLog K T ∘ d.V)
    d.schoutenNormal p + κ ≤ r * (A+κ) ∧
      (r * (A+κ) = d.schoutenNormal p + κ ↔ d.W d.x = 1) ∧
      ((3*N-4)/(2*N-3) ≤ p →
        (∀ i, -(N-1) * K^2 ≤ d.coordinateRicci i i d.x) → -κ ≤ A) := by
  obtain ⟨hd,hr,hω,hρ,h₁,h₂⟩ := ball_derivatives hk ht hT
  obtain ⟨_,_,hB,hB'⟩ := profile_coefficients h hk ht hf
  have hchange := d.weak_normal_change hn h hk ht hf hO hsy he hω
  rw [show (Fintype.card ι:ℝ) = N-1 by simp,hρ,h₁,h₂] at hchange
  rw [show (Fintype.card ι:ℝ)+1 = N by simp] at hB'
  obtain ⟨hbound,heq⟩ := hyperbolic_ball_bound hn (zero_lt_one.trans h.hp) hp
    (div_pos (c_pos K _) (s_pos hk ht)) hd hB hB' d.w_pos hw hr hchange
  intro t κ r A
  refine ⟨hbound,heq,?_⟩
  intro hpp hRic
  have hA := d.schouten_lower hn hpp (hp.trans hn.le) hRic
  have hr' : 0 < r := (Real.exp_pos _).trans_eq hρ
  exact neg_le_iff_add_nonneg.mpr (nonneg_of_mul_nonneg_right
    ((neg_le_iff_add_nonneg.mp hA).trans hbound) hr')

end PLaplace.Normal.LocalData
end

noncomputable section
namespace PLaplace.Conformal
open Set Filter Topology MeasureTheory Flux

/-- On the model, identify the affine coordinate with the actual integral
to infinity. Divergence of length at zero forces the slope in this
coordinate to be strictly positive, including in the logarithmic case. -/
theorem normalized_zero_iff_affine {m : ℕ} {p K : ℝ} {ω : ℝ → ℝ}
    (hm : 0 < m) (hp : 1 < p) (hk : 0 < K) (hω : ContDiffOn ℝ 2 ω (Ioi 0))
    (hdiv : ∀ M : ℝ, ∃ s, 0 < s ∧ s < 1 ∧ M < ∫ x in s..(1:ℝ), Real.exp (ω x)) :
    ∃ G : ℝ → ℝ, (∀ t > 0, Tendsto
      (fun R => ∫ x in t..R, (S K x) ^ (-(m:ℝ)/(p-1))) atTop (𝓝 (G t))) ∧
    ((∀ t, 0 < t → radial ((m:ℝ)+1) p ((m:ℝ)*(C K t / S K t)) (deriv ω t)
        (deriv (deriv ω) t) = 0) ↔
      ∃ a b : ℝ, 0 < b ∧ ∀ t, 0 < t →
        transformed (((m:ℝ)+1-p)/(2*(p-1))) ω t = a + b * G t) := by
  obtain ⟨A,hG⟩ := Green.primitive_normalization hm hp hk
  let G := Green.primitive m p K A
  let H := fun x => S K x ^ ((m:ℝ)/(p-1))
  let l := ((m:ℝ)+1-p)/(2*(p-1))
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt G (-(H x)⁻¹) x := by
    dsimp only [H]
    rw [← Real.rpow_neg (s_pos hk hx).le,← neg_div]
    exact Green.primitive_deriv m p A hk hx
  have hw (x : ℝ) (hx : 0 < x) : HasDerivAt ω (deriv ω x) x :=
    ((hω.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (deriv ω) (deriv (deriv ω) x) x := by
    have h : ContDiffAt ℝ 1 (deriv ω) x :=
      Normal.part_regularAt (n := 1) (hω.contDiffAt (Ioi_mem_nhds hx)) 1
    exact (h.differentiableAt (by norm_num)).hasDerivAt
  have hH (x : ℝ) (hx : 0 < x) :
      HasDerivAt H ((m:ℝ)*(C K x / S K x)/(p-1)*H x) x := by
    have hs := s_pos hk hx
    refine ((s_deriv hk x).rpow_const (p := (m:ℝ)/(p-1)) (Or.inl hs.ne')).congr_deriv ?_
    dsimp [H]
    rw [Real.rpow_sub_one hs.ne']
    ring
  have hpos (x : ℝ) (hx : 0 < x) : 0 < H x := Real.rpow_pos_of_pos (s_pos hk hx) _
  have he := radial_zero_iff_affine (n := (m:ℝ)+1) (h := fun t => (m:ℝ)*(C K t / S K t))
    hp hD hw hd hH hpos
  refine ⟨G,hG,?_⟩
  constructor
  · intro hzero
    obtain ⟨a,b,hab⟩ := he.mp hzero
    refine ⟨a,b,?_,hab⟩
    have ht : deriv ω 1 < 0 := factor_negative (n := (m:ℝ)+1) hk hp one_pos hω (by
      intro x hx
      rw [show (m:ℝ)+1-1 = (m:ℝ) by ring]
      exact (hzero x hx).le) hdiv
    have eq : transformed l ω =ᶠ[𝓝 (1:ℝ)] fun x => a + b*G x := by
      filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with x hx
      exact hab x hx
    have hd' := (((hD 1 one_pos).const_mul b).const_add a).congr_of_eventuallyEq eq
    have hh := (transformed_derivative l (hw 1 one_pos)).unique hd'
    by_contra! hb
    have hlt := mul_neg_of_pos_of_neg (Real.exp_pos (l * ω 1)) ht
    rw [hh] at hlt
    exact hlt.not_ge (mul_nonneg_of_nonpos_of_nonpos hb
      (neg_nonpos.mpr (inv_pos.mpr (hpos 1 one_pos)).le))
  · rintro ⟨a,b,_,hab⟩
    exact he.mpr ⟨a,b,hab⟩

end PLaplace.Conformal
end

noncomputable section
namespace PLaplace.Normal.LocalData
open Set Filter Topology Flux Hyperbolic

/-- Near the model pole the hemisphere threshold is strict. The
coefficient in the defect is obtained from the flux limit. -/
theorem hemisphere_threshold_near_pole {K p : ℝ} {m : ℕ} {U Y f : ℝ → ℝ}
    (h : Radial m p (S K) f U Y) (hk : 0 < K) (hp : 2 < p) (hn : 2 < (m:ℝ)+1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      2 * ((((m:ℝ)+1+p-2)/2*K^2) * (1+(1 / C K t)^2)) <
        p * (K^2 * S K t / C K t * source p U f t) := by
  have hu : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) :=
    ((h.cu 0 le_rfl).mono Ioi_subset_Ici_self).tendsto
  have hf := (h.fc.continuousAt (isOpen_Ioi.mem_nhds (h.pos 0 le_rfl))).tendsto.comp hu
  have hc : Tendsto (C K) (𝓝[>] 0) (𝓝 1) := by
    simpa [C] using ((c_deriv hk 0).continuousAt.continuousWithinAt
      (s := Ioi 0)).tendsto
  have ha : Tendsto (fun t => K^2*S K t / C K t * source p U f t)
      (𝓝[>] 0) (𝓝 (K^2*((m:ℝ)+1))) := by
    have hf₀ := h.fpos _ (h.pos 0 le_rfl)
    have hlim := ((tendsto_const_nhds (x := K^2)).mul hf).div
      (hc.mul (Phase.speed_asymptotic h hk))
      (by positivity : 1 * (f (U 0) / ((m:ℝ)+1)) ≠ 0)
    rw [show K^2*f (U 0) / (1 * (f (U 0) / ((m:ℝ)+1))) = K^2*((m:ℝ)+1) by
      field_simp] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hs := s_pos hk ht
    have hC := c_pos K t
    have hy := Real.rpow_pos_of_pos (speed_pos h hk ht) (p-1)
    change K^2 * f (U t) / (C K t * (Y t ^ (p-1) / S K t)) =
      K^2 * S K t / C K t * source p U f t
    rw [source,abs_deriv_eq h ht]
    field_simp
  have hb : Tendsto (fun t => 2 * ((((m:ℝ)+1+p-2)/2*K^2) * (1+(1 / C K t)^2)))
      (𝓝[>] 0) (𝓝 (2 * ((((m:ℝ)+1+p-2)/2*K^2) * (1+(1 / (1:ℝ))^2)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (tendsto_const_nhds.add ((tendsto_const_nhds.div hc one_ne_zero).pow 2)))
  apply hb.eventually_lt ((tendsto_const_nhds (x := p)).mul ha)
  nlinarith only [mul_pos (mul_pos (sub_pos.mpr hn) (sub_pos.mpr hp)) (sq_pos_of_pos hk)]

end PLaplace.Normal.LocalData
end
