module

public import LocalControl

/-! # From centre estimates to local and global estimates -/

@[expose] public section

noncomputable section
namespace PLaplace.Selection
open Bundle Manifold Set MeasureTheory TauCeti.Manifold Metric Filter Topology
open PLaplace.Existence PLaplace.VolumeTransfer
open PLaplace.Dirichlet.Drop.Superlevel PLaplace.Normal.LocalData
open scoped Manifold ContDiff

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

universe v

variable {m : ℕ} {p χ C a b L A₀ β Q : ℝ}

/-- The source may initially be specified only at positive heights.
Extend it continuously at zero, preserving both the normalized source
and the integral used in the Pohozaev condition. -/
theorem tail_extension {σ : ℝ} {f : ℝ → ℝ} (hσ : 0 ≤ σ)
    (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hpos : ∀ s > 0, 0 < f s)
    (hmon : MonotoneOn f (Ioi 0)) (hd : ∀ s > σ, s * deriv f s ≤ L * f s) :
    ∃ g : ℝ → ℝ, TailControl g σ (max L 0) ∧ ContDiffOn ℝ 2 g (Ioi 0) ∧
      (∀ s > 0, g s = f s) ∧ (∀ p s : ℝ, 0 < s → Scale.H g p s = Scale.H f p s) ∧
      (∀ p s : ℝ, 0 < s → factor g p s = factor f p s) ∧
      ∀ s > 0, (∫ t in (0:ℝ)..s, g t) = ∫ t in (0:ℝ)..s, f t := by
  obtain ⟨g,hg,hgm,he,hint⟩ := positive_extension hpos hmon hf.continuousOn
  have hg' : ContDiffOn ℝ 2 g (Ioi 0) := hf.congr (fun x hx => he x hx)
  have hpow := dilation_of_derivative hσ hpos (fun _ hx =>
    (hf.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds (hσ.trans_lt hx))) hd
  have hH (p s : ℝ) (hs : 0 < s) : Scale.H g p s = Scale.H f p s := by
    unfold Scale.H
    rw [he _ hs]
  refine ⟨g,⟨hσ,le_max_right _ _,hg,fun x hx => (hpos _ hx).trans_eq (he x hx).symm,
    hgm,Hyperbolic.sourceLip_of_c2 hg',?_⟩,hg',he,hH,?_,hint⟩
  · intro x hx y hy
    have hx' := hσ.trans_lt hx
    rw [he _ (hx'.trans_le hy),he _ hx']
    exact (hpow x hx y hy).trans
      (Real.rpow_le_rpow_of_exponent_le ((one_le_div hx').mpr hy) (le_max_left _ _))
  intro p s hs
  unfold factor
  rw [hH _ _ hs]

/-- A uniform constant before choosing the manifold, the equation or
the solution. Use the zero shift for the logarithmic substitution. -/
theorem logarithmic_family (m : ℕ) (hp : 1 < p) (hχ : 1 < χ)
    (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) :
    ∃ A > 0, ∀ {X : Type v} [MetricSpace X] {K R D : ℝ} {u G : X → ℝ}
      {f : ℝ → ℝ} {Ω : Set X} {x : X}, ManifoldData m p χ C a b K u G f Ω →
      0 ≤ K → 0 < R → 0 ≤ D → ball x (2*R) ⊆ Ω →
      (∀ z ∈ ball x (2*R), |Scale.H f p (u z)| ≤ D^p) →
      ∀ z ∈ ball x R, G z / u z ≤ A*(R⁻¹+K+D) := by
  obtain ⟨A,hA,he⟩ := logarithmic (Fin m) hp ha hb hχ hC
  refine ⟨A,hA,?_⟩
  intro X _ K R D u G f Ω x h hK hR hD hsub hH
  obtain ⟨_,hpos,hch,E,H,e₁,e₂,e₃,h₁,I,hI,hX,hi,hg,hg',hm,hc,hd,_,_,hu,_,rfl⟩ := h
  have : ProperSpace X := properSpace_of_completeSpace I
  have : IsContinuousRiemannianBundle E (fun z : X ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun z : X ↦ TangentSpace I z)
  have huc := hu.mono hsub
  have hpo (z : X) (hz : z ∈ ball x (2*R)) := hpos z (hsub hz)
  let F := fun z => ‖mgradient I u z‖ / u z
  let w := fun z => -Real.log (u z)
  have hcv : ContinuousOn w (ball x (2*R)) :=
    (huc.continuousOn.log (fun z hz => (hpo z hz).ne')).neg
  have hcf : ContinuousOn F (ball x (2*R)) :=
    (continuousOn_norm_mgradient isOpen_ball huc).div huc.continuousOn
      (fun z hz => (hpo z hz).ne')
  have hv (z : X) (hz : z ∈ ball x (2*R)) :
      MDifferentiableAt I 𝓘(ℝ) w z ∧ ‖mgradient I w z‖ = F z := by
    have hu' := (huc.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by norm_num)
    have hder : HasDerivAt (fun t => -Real.log t) (-(u z)⁻¹) (u z) :=
      (Real.hasDerivAt_log (hpo z hz).ne').neg
    refine ⟨hder.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp z hu',?_⟩
    change ‖mgradient I ((fun t => -Real.log t) ∘ u) z‖ = ‖mgradient I u z‖ / u z
    rw [mgradient_comp_hasDerivAt hder hu',norm_smul,Real.norm_eq_abs,abs_neg,abs_inv,
      abs_of_pos (hpo z hz),inv_mul_eq_div]
  have hch0 := hch 0 le_rfl
  simp only [add_zero,sub_zero] at hch0
  refine he hR hK hD (geodesic_ball_preconnected (I := I) x _) F w f hcf hcv
    (fun y hy => div_nonneg (norm_nonneg _) (hpo y hy).le) ?_ ?_
    (fun y hy hk hball => hch0 y hy hk (hball.trans hsub))
  · intro y hy
    rw [exp_source]
    simp only [w,neg_neg,Real.exp_log (hpo y hy)]
    exact hH _ hy
  intro y s M hs hy hbound
  exact gradient_distance_ball hs (fun z hz => (hv z (hy hz)).1)
    (fun z hz => (hv z (hy hz)).2.trans_le (hbound z hz))

def LocalEstimate (m : ℕ) (p χ C a b L A₀ β P : ℝ) : Prop :=
  ∀ {X : Type v} [MetricSpace X] {K R D σ : ℝ} {u G : X → ℝ} {f : ℝ → ℝ}
    {Ω : Set X} {o : X},
    ManifoldData m p χ C a b K u G f Ω → TailControl f σ L →
    ContDiffOn ℝ 1 f (Ioi 0) → 0 < R → 0 ≤ K → 0 ≤ D → ball o (2*R) ⊆ Ω →
    (∀ s ∈ Ioc 0 σ, factor f p s ≤ D) →
    (∀ s > σ, ∀ t ≥ s, Scale.H f p t / Scale.H f p s ≤ A₀ * (t / s)^β) →
    (p < (m:ℝ)+1 → ∀ s > σ,
      s*f s ≤ (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ x in (0:ℝ)..s, f x)) →
    ∀ x ∈ ball o R, G x / u x + factor f p (u x) ≤ P * (R⁻¹+K+D)

/-- Cover the larger ball with interior balls of radius R/4, then
estimate the logarithmic gradient on the smaller ball. -/
theorem CenterControl.local_estimate (ctl : CenterControl.{v} m p χ C a b L A₀ β Q)
    (hp : 1 < p) (hχ : 1 < χ) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hQ : 0 < Q) :
    ∃ P > 0, LocalEstimate.{v} m p χ C a b L A₀ β P := by
  obtain ⟨A,hA,he⟩ := logarithmic_family.{v} m hp hχ hC ha hb
  refine ⟨(A*(1+Q)+Q)*4,by positivity,?_⟩
  intro X _ K R D σ u G f Ω o h ht hf hR hK hD hsub hlo hratio hpoho x hx
  let S := (R/4)⁻¹+K+D
  have hS : 0 < S := by unfold S; positivity
  have hr : 0 < R/4 := by positivity
  have hdom (y : X) (hy : y ∈ ball x (2*(R/4))) : closedBall y (R/4) ⊆ Ω := by
    intro z hz
    exact hsub (mem_ball.mpr (by
      linarith only [mem_closedBall.mp hz,mem_ball.mp hy,mem_ball.mp hx,hR,
        dist_triangle z y o,dist_triangle y x o]))
  have hsub' : ball x (2*(R/4)) ⊆ Ω :=
    fun y hy => hdom y hy (mem_closedBall_self hr.le)
  have hbound (y : X) (hy : y ∈ ball x (2*(R/4))) : factor f p (u y) ≤ Q*S :=
    ctl h ht hf hr hK hD (hdom y hy) hlo hratio hpoho
  have hpow (y : X) (hy : y ∈ ball x (2*(R/4))) : |Scale.H f p (u y)| ≤ (Q*S)^p := by
    have hpos := h.2.1 y (hsub' hy)
    have ht' : 0 < factor f p (u y) := factor_pos hpos ht.hp
    rw [← factor_pow hp hpos ht.hp,abs_of_pos (Real.rpow_pos_of_pos ht' _)]
    exact Real.rpow_le_rpow ht'.le (hbound y hy) (zero_lt_one.trans hp).le
  have hgrad := he h hK hr (mul_pos hQ hS).le hsub' hpow x (mem_ball_self hr)
  have hlocal : (R/4)⁻¹+K+Q*S ≤ (1+Q)*S := by
    rw [add_mul,one_mul]
    exact add_le_add (le_add_of_nonneg_right hD) le_rfl
  have hlarge : S ≤ 4*(R⁻¹+K+D) := by
    have hh : (R/4)⁻¹ = 4*R⁻¹ := by field_simp
    unfold S
    linarith only [hK,hD,hh]
  calc
    _ ≤ A*((1+Q)*S)+Q*S := add_le_add (hgrad.trans (mul_le_mul_of_nonneg_left hlocal hA.le))
      (hbound x (mem_ball_self (by positivity)))
    _ = (A*(1+Q)+Q)*S := by ring
    _ ≤ (A*(1+Q)+Q)*(4*(R⁻¹+K+D)) := mul_le_mul_of_nonneg_left hlarge (by positivity)
    _ = _ := by ring

variable {X : Type v} [MetricSpace X] {u G : X → ℝ} {f : ℝ → ℝ} {K D σ : ℝ}

/-- With zero Ricci parameter and threshold zero, arbitrary radii give a contradiction. -/
theorem CenterControl.no_entire [Nonempty X]
    (ctl : CenterControl.{v} m p χ C a b L A₀ β Q)
    (h : ManifoldData m p χ C a b 0 u G f univ)
    (ht : TailControl f 0 L) (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hratio : ∀ s > 0, ∀ t ≥ s, Scale.H f p t / Scale.H f p s ≤ A₀ * (t/s)^β)
    (hpoho : p < (m:ℝ)+1 → ∀ s > 0,
      s*f s ≤ (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ z in (0:ℝ)..s, f z)) : False := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : 0 < factor f p (u x) := factor_pos (h.2.1 x (mem_univ _)) ht.hp
  have hctrl (R : ℝ) (hR : 0 < R) : factor f p (u x) ≤ Q*R⁻¹ := by
    have hlo : ∀ s ∈ Ioc (0:ℝ) 0, factor f p s ≤ 0 := by simp
    simpa only [add_zero] using ctl h ht hf hR le_rfl le_rfl
      (subset_univ (closedBall x R)) hlo hratio hpoho
  have hlim : Tendsto (fun R : ℝ => Q*R⁻¹) atTop (𝓝 0) := by
    have hg : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [mul_zero] using hg.const_mul Q
  exact hx.not_ge (ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hctrl))

/-- Boundedness and the continuation gradient weight at arbitrary p,
assuming H tends to infinity. Only radius one is used. -/
theorem CenterControl.global_gradient (ctl : CenterControl.{v} m p χ C a b L A₀ β Q)
    (hp : 1 < p) (hχ : 1 < χ) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hQ : 0 < Q)
    (h : ManifoldData m p χ C a b K u G f univ)
    (ht : TailControl f σ L) (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hlo : ∀ s ∈ Ioc 0 σ, factor f p s ≤ D)
    (hratio : ∀ s > σ, ∀ t ≥ s, Scale.H f p t / Scale.H f p s ≤ A₀ * (t/s)^β)
    (hpoho : p < (m:ℝ)+1 → ∀ s > σ,
      s*f s ≤ (((m:ℝ)+1)*p/((m:ℝ)+1-p))*(∫ z in (0:ℝ)..s, f z))
    (hH : Tendsto (Scale.H f p) atTop atTop) :
    BddAbove (range u) ∧ ∃ T ≥ 0, ∀ x, G x ≤ T * u x ^ (1/p) := by
  obtain ⟨P,hP,he⟩ := ctl.local_estimate hp hχ hC ha hb hQ
  let B := P*((1:ℝ)⁻¹+K+D)
  have hB : 0 < B := by unfold B; positivity
  have hpos (x : X) := h.2.1 x (mem_univ _)
  have hμ (x : X) : 0 < factor f p (u x) := factor_pos (hpos x) ht.hp
  have hsum (x : X) : G x / u x + factor f p (u x) ≤ B :=
    he h ht hf zero_lt_one hK hD (subset_univ (ball x (2*1))) hlo hratio hpoho
      x (mem_ball_self zero_lt_one)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hH.eventually (eventually_gt_atTop (B^p)))
  have hbd (x : X) : u x ≤ T := by
    by_contra! hlarge
    have hfac := (le_add_of_nonneg_left
      (div_nonneg (h.proper.2.2 x) (hpos x).le)).trans (hsum x)
    have hx : Scale.H f p (u x) ≤ B^p := by
      rw [← factor_pow hp (hpos x) ht.hp]
      exact Real.rpow_le_rpow (hμ x).le hfac (zero_lt_one.trans hp).le
    exact (hT _ hlarge.le).not_ge hx
  have hp' := zero_lt_one.trans hp
  have he' : 0 ≤ 1 - 1/p := sub_nonneg.mpr ((div_le_iff₀ hp').mpr (by simpa using hp.le))
  refine ⟨⟨T,?_⟩,B*(max T 0)^(1-1/p),by positivity,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hbd x
  intro x
  have hg := (le_add_of_nonneg_right (hμ x).le).trans (hsum x)
  calc
    _ ≤ B*u x := (div_le_iff₀ (hpos x)).mp hg
    _ = B*(u x)^(1-1/p)*(u x)^(1/p) := by
      rw [mul_assoc B ((u x)^(1-1/p)) ((u x)^(1/p)),← Real.rpow_add (hpos x),
        sub_add_cancel,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hpos x).le ((hbd x).trans (le_max_left _ _)) he') hB.le)
      (Real.rpow_nonneg (hpos x).le _)

end PLaplace.Selection
end
